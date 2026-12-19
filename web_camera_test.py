import base64
import csv
import hmac
import io
import json
import mimetypes
import os
import re
import secrets
import sqlite3
import shutil
import tempfile
import threading
import time
import uuid
import zipfile
import zlib
from collections import defaultdict, deque
from datetime import datetime, timezone
from io import BytesIO
from pathlib import Path
from urllib.parse import urlencode, urlparse

import requests
from flask import (
    Flask,
    abort,
    flash,
    jsonify,
    redirect,
    render_template_string,
    request,
    send_file,
    send_from_directory,
    session,
    url_for,
)
from flask.sessions import SecureCookieSessionInterface
from itsdangerous import BadSignature, URLSafeTimedSerializer
import qrcode
from PIL import Image, ImageDraw, ImageFont
from openpyxl.utils.exceptions import InvalidFileException
from werkzeug.security import check_password_hash, generate_password_hash
from werkzeug.utils import secure_filename
from googleapiclient.errors import HttpError

from drive_db import save_unit_refresh_token
from excel_importer import (
    ALL_STATUSES,
    DEPARTED_STATUSES,
    build_person_match_key,
    parse_excel_personnel,
)
from drive_helper import (
    DEPARTED_SIBLING_FOLDER,
    DriveHelperError,
    build_drive_folder_path,
    ensure_anyone_reader,
    find_existing_folder_path,
    find_or_create_folder_path,
    get_drive_service,
    get_drive_service_for_unit,
    move_member_folder,
    move_member_to_departed_folder,
    sanitize_folder_name,
    upload_file_to_drive,
)


BASE_DIR = Path(__file__).resolve().parent
MEDIA_DIR = BASE_DIR / "media_test"
ASSIGNMENTS_FILE = BASE_DIR / "gan_media_test.json"
ACCOUNTS_FILE = BASE_DIR / "accounts_test.json"
PERSONNEL_FILE = BASE_DIR / "personnel_data.json"
DATABASE_FILE = BASE_DIR / "data" / "nhat_ky.db"
UNIT_DATA_DIR = BASE_DIR / "unit_data"
UNIT_DATA_MIGRATION_MARKER = UNIT_DATA_DIR / ".legacy_split_v1"
FILE_LOCK = threading.Lock()
ACCOUNT_LOCK = threading.RLock()
PERSONNEL_LOCK = threading.RLock()
UNIT_DATA_LOCK = threading.RLock()
DRIVE_CACHE_TTL_SECONDS = 300
DRIVE_CACHE_LOCK = threading.RLock()
DRIVE_SERVICE_CACHE = {"service": None, "expires_at": 0.0}
DRIVE_SERVICE_CACHE_BY_UNIT = {}
DRIVE_FOLDER_CACHE = {}
DRIVE_FOLDER_CACHE_EXPIRES_AT = {}
DRIVE_CACHE_GENERATION = {}
DRIVE_EXPORT_ZIP_JOB_TTL_SECONDS = 300
DRIVE_EXPORT_ZIP_JOB_MAX_COUNT = 8
DRIVE_EXPORT_ZIP_JOBS = {}
DRIVE_EXPORT_ZIP_JOBS_LOCK = threading.Lock()
UNIT_CODE_PATTERN = re.compile(
    r"^c[1-9][0-9]{0,2}(?:d[1-9][0-9]{0,2})?"
    r"e[1-9][0-9]{0,2}(?:f[1-9][0-9]{0,2})?$"
)
USERNAME_PATTERN = re.compile(r"^[a-zA-Z0-9_]{3,32}$")
GOOGLE_DRIVE_SCOPE = "https://www.googleapis.com/auth/drive"


def _load_flask_secret_key():
    configured_secret = (
        os.environ.get("SECRET_KEY", "").strip()
        or os.environ.get("FLASK_SECRET_KEY", "").strip()
    )
    if configured_secret:
        return configured_secret

    secret_file = Path.home() / ".nhatkyon" / "flask_secret_key"
    try:
        secret_file.parent.mkdir(parents=True, exist_ok=True)
        try:
            with secret_file.open("x", encoding="ascii") as secret_stream:
                configured_secret = secrets.token_hex(32)
                secret_stream.write(configured_secret)
        except FileExistsError:
            configured_secret = secret_file.read_text(encoding="ascii").strip()
    except (OSError, UnicodeError) as error:
        raise RuntimeError(
            "Không thể đọc hoặc tạo khóa phiên ổn định; hãy cấu hình SECRET_KEY hoặc FLASK_SECRET_KEY."
        ) from error
    if not configured_secret:
        raise RuntimeError(
            "Khóa phiên trống; hãy cấu hình SECRET_KEY hoặc FLASK_SECRET_KEY."
        )
    return configured_secret


class ProxyAwareSessionInterface(SecureCookieSessionInterface):
    def get_cookie_secure(self, app):
        forwarded_proto = request.headers.get(
            "X-Forwarded-Proto", ""
        ).rsplit(",", 1)[-1].strip().lower()
        return app.config["SESSION_COOKIE_SECURE"] and (
            request.is_secure or forwarded_proto == "https"
        )


PERSONNEL_FIELDS = (
    "stt",
    "ho_ten",
    "nhap_ngu",
    "cap_bac",
    "chuc_vu",
    "ngay_sinh",
    "dan_toc",
    "ton_giao",
    "van_hoa",
    "doan_dang",
    "ho_ten_cha",
    "ho_ten_me",
    "dia_chi",
    "don_vi",
    "ghi_chu",
    "ngay_ve_don_vi",
    "ngay_roi_don_vi",
    "sdt",
    "trung_doi",
    "khau_tieu_doi",
    "trang_thai",
)


class DriveExportSelectionError(ValueError):
    pass


SAMPLE_PEOPLE = [
    "Nguyễn Văn An",
    "Trần Thị Bình",
    "Lê Văn Cường",
    "Phạm Thị Dung",
    "Hoàng Văn Đức",
    "Vũ Thị Hoa",
    "Đặng Văn Hùng",
    "Bùi Thị Lan",
    "Đỗ Văn Minh",
    "Ngô Thị Mai",
]


def _load_legacy_personnel():
    if not DATABASE_FILE.is_file():
        return [
            {
                "id": f"sample-{index}",
                "ho_ten": name,
                "trung_doi": "",
                "khau_tieu_doi": "",
                "don_vi": "",
                "trang_thai": "Công tác tại đơn vị",
            }
            for index, name in enumerate(SAMPLE_PEOPLE)
        ]

    database_uri = f"{DATABASE_FILE.as_uri()}?mode=ro"
    connection = sqlite3.connect(database_uri, uri=True)
    try:
        connection.row_factory = sqlite3.Row
        columns = {
            row["name"] for row in connection.execute("PRAGMA table_info(quan_nhan)")
        }
        required_columns = {"id", "ho_ten", "trung_doi", "tieu_doi"}
        if not required_columns.issubset(columns):
            raise RuntimeError("Bảng quan_nhan thiếu cột dữ liệu quân nhân cần thiết.")
        rows = connection.execute(
            """
            SELECT id, ho_ten, trung_doi, tieu_doi
            FROM quan_nhan
            WHERE ho_ten IS NOT NULL AND trim(ho_ten) <> ''
            ORDER BY ho_ten COLLATE NOCASE
            """
        ).fetchall()
    finally:
        connection.close()

    if rows:
        return [
            {
                "id": str(row["id"]),
                "ho_ten": row["ho_ten"].strip(),
                "trung_doi": row["trung_doi"] or "",
                "khau_tieu_doi": row["tieu_doi"] or "",
                "don_vi": "",
                "trang_thai": "Công tác tại đơn vị",
            }
            for row in rows
        ]
    return [
        {
            "id": f"sample-{index}",
            "ho_ten": name,
            "trung_doi": "",
            "khau_tieu_doi": "",
            "don_vi": "",
            "trang_thai": "Công tác tại đơn vị",
        }
        for index, name in enumerate(SAMPLE_PEOPLE)
    ]


def _normalize_personnel_record(record):
    person = dict(record)
    name = str(person.get("ho_ten") or person.get("name") or "").strip()
    squad = str(
        person.get("khau_tieu_doi") or person.get("tieu_doi") or ""
    ).strip()
    departure_date = str(person.get("ngay_roi_don_vi") or "").strip()
    status = str(person.get("trang_thai") or "").strip()
    if status not in ALL_STATUSES and status != "Đã rời khỏi đơn vị":
        status = "Đã xuất ngũ" if departure_date else "Công tác tại đơn vị"

    person["id"] = str(person.get("id") or uuid.uuid4().hex)
    person["ho_ten"] = name
    person["name"] = name
    person["trung_doi"] = str(person.get("trung_doi") or "").strip()
    person["khau_tieu_doi"] = squad
    person["tieu_doi"] = squad
    person["don_vi"] = str(person.get("don_vi") or "").strip()
    person["ngay_roi_don_vi"] = departure_date
    person["trang_thai"] = status
    person["da_roi_don_vi"] = status in DEPARTED_STATUSES or bool(departure_date)
    person["drive_folder_name"] = str(person.get("drive_folder_name") or name)
    return person


def _normalize_unit_code(value):
    unit_code = str(value or "").strip().lower()
    if not UNIT_CODE_PATTERN.fullmatch(unit_code):
        raise ValueError("Mã đơn vị không hợp lệ. Ví dụ: c16e5 hoặc c16e6.")
    return unit_code


def _unit_code_components(unit_code):
    match = re.fullmatch(
        r"c([1-9][0-9]{0,2})(?:d([1-9][0-9]{0,2}))?"
        r"e([1-9][0-9]{0,2})(?:f([1-9][0-9]{0,2}))?",
        _normalize_unit_code(unit_code),
    )
    if match is None:
        raise ValueError("Mã đơn vị không hợp lệ.")
    return {
        "c": match.group(1),
        "d": match.group(2) or "",
        "e": match.group(3),
        "f": match.group(4) or "",
    }


def _stored_unit_code(value):
    unit_code = str(value or "").strip().lower()
    return unit_code if UNIT_CODE_PATTERN.fullmatch(unit_code) else ""


def _unit_storage_paths(unit_code):
    code = _normalize_unit_code(unit_code)
    tenant_dir = UNIT_DATA_DIR / code
    return (
        tenant_dir / "personnel_data.json",
        tenant_dir / "gan_media_test.json",
        tenant_dir / "media_test",
    )


def _write_json_list(path, records):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary_file = path.with_name(f".{path.name}.{uuid.uuid4().hex}.tmp")
    try:
        temporary_file.write_text(
            json.dumps(records, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )
        os.replace(temporary_file, path)
    finally:
        if temporary_file.exists():
            temporary_file.unlink()


def _legacy_json_list(path, label):
    if not path.is_file():
        return []
    records = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(records, list) or any(
        not isinstance(record, dict) for record in records
    ):
        raise ValueError(f"{label} phải chứa một danh sách JSON.")
    return records


def _ensure_legacy_unit_data_split():
    with UNIT_DATA_LOCK:
        if UNIT_DATA_MIGRATION_MARKER.is_file():
            return

        personnel_by_unit = defaultdict(list)
        person_units_by_id = {}
        person_units_by_name = defaultdict(set)
        legacy_people = _legacy_json_list(PERSONNEL_FILE, "personnel_data.json")
        if not legacy_people and not PERSONNEL_FILE.is_file():
            legacy_people = _load_legacy_personnel()

        for raw_person in legacy_people:
            unit_code = _stored_unit_code(raw_person.get("don_vi"))
            if not unit_code:
                continue
            person = dict(raw_person)
            person["don_vi"] = unit_code
            personnel_by_unit[unit_code].append(person)
            normalized_person = _normalize_personnel_record(person)
            person_units_by_id[normalized_person["id"]] = unit_code
            person_name = normalized_person["ho_ten"].casefold()
            if person_name:
                person_units_by_name[person_name].add(unit_code)

        assignments_by_unit = defaultdict(list)
        media_by_unit = defaultdict(set)
        for assignment in _legacy_json_list(ASSIGNMENTS_FILE, "gan_media_test.json"):
            assigned_people = assignment.get("people", [])
            if not isinstance(assigned_people, list):
                continue
            top_level_unit = _stored_unit_code(assignment.get("unit_code"))
            people_by_unit = defaultdict(list)
            for assigned_person in assigned_people:
                unit_code = ""
                if isinstance(assigned_person, dict):
                    unit_code = _stored_unit_code(
                        assigned_person.get("unit_code")
                    ) or top_level_unit
                    if not unit_code:
                        unit_code = person_units_by_id.get(
                            str(assigned_person.get("person_id") or "")
                        ) or ""
                    if not unit_code:
                        person_name = str(
                            assigned_person.get("name")
                            or assigned_person.get("ho_ten")
                            or ""
                        ).strip().casefold()
                        matching_units = person_units_by_name.get(person_name, set())
                        if len(matching_units) == 1:
                            unit_code = next(iter(matching_units))
                elif isinstance(assigned_person, str):
                    unit_code = top_level_unit
                    if not unit_code:
                        matching_units = person_units_by_name.get(
                            assigned_person.strip().casefold(), set()
                        )
                        if len(matching_units) == 1:
                            unit_code = next(iter(matching_units))

                if not unit_code:
                    continue
                migrated_person = (
                    dict(assigned_person)
                    if isinstance(assigned_person, dict)
                    else assigned_person
                )
                if isinstance(migrated_person, dict):
                    migrated_person["unit_code"] = unit_code
                people_by_unit[unit_code].append(migrated_person)

            for unit_code, unit_people in people_by_unit.items():
                migrated_assignment = dict(assignment)
                migrated_assignment["unit_code"] = unit_code
                migrated_assignment["people"] = unit_people
                assignments_by_unit[unit_code].append(migrated_assignment)
                filename = str(assignment.get("filename") or "")
                if (
                    filename
                    and Path(filename).name == filename
                    and secure_filename(filename) == filename
                ):
                    media_by_unit[unit_code].add(filename)

        for unit_code in set(personnel_by_unit) | set(assignments_by_unit):
            personnel_path, assignments_path, media_dir = _unit_storage_paths(unit_code)
            _write_json_list(personnel_path, personnel_by_unit[unit_code])
            _write_json_list(assignments_path, assignments_by_unit[unit_code])
            media_dir.mkdir(parents=True, exist_ok=True)
            for filename in media_by_unit[unit_code]:
                source = MEDIA_DIR / filename
                destination = media_dir / filename
                if source.is_file() and not destination.exists():
                    shutil.copy2(source, destination)

        UNIT_DATA_DIR.mkdir(parents=True, exist_ok=True)
        UNIT_DATA_MIGRATION_MARKER.write_text("done\n", encoding="ascii")


def _unique_drive_folder_name(person):
    discriminator = (
        person["khau_tieu_doi"]
        or person["trung_doi"]
        or person["don_vi"]
        or "Chưa rõ đơn vị"
    )
    return f"{person['ho_ten']} ({discriminator} #{person['id'][-6:]})"


def _personnel_records(unit_code):
    _ensure_legacy_unit_data_split()
    personnel_path, _, _ = _unit_storage_paths(unit_code)
    with PERSONNEL_LOCK:
        records = _legacy_json_list(personnel_path, "personnel_data.json")
        people = []
        code = _normalize_unit_code(unit_code)
        for record in records:
            record_unit = _stored_unit_code(record.get("don_vi"))
            if record_unit and record_unit != code:
                raise ValueError(
                    "Tệp hồ sơ đơn vị chứa dữ liệu thuộc mã đơn vị khác."
                )
            person = _normalize_personnel_record(record)
            person["don_vi"] = code
            people.append(person)
        return people


def write_personnel_records(records, unit_code):
    _ensure_legacy_unit_data_split()
    code = _normalize_unit_code(unit_code)
    personnel_path, _, _ = _unit_storage_paths(code)
    scoped_records = []
    for record in records:
        record_unit = _stored_unit_code(record.get("don_vi"))
        if record_unit and record_unit != code:
            raise ValueError("Không thể ghi hồ sơ thuộc đơn vị khác.")
        person = _normalize_personnel_record(record)
        person["don_vi"] = code
        scoped_records.append(person)
    with PERSONNEL_LOCK:
        _write_json_list(personnel_path, scoped_records)


def load_personnel(include_departed=False, unit_code=None):
    code = _normalize_unit_code(unit_code)
    people = [
        _normalize_personnel_record(person) for person in _personnel_records(code)
    ]
    name_totals = {}
    for person in people:
        key = person["ho_ten"].casefold()
        name_totals[key] = name_totals.get(key, 0) + 1

    for person in people:
        name_key = person["ho_ten"].casefold()
        person["is_duplicate_name"] = name_totals[name_key] > 1
        if person["is_duplicate_name"]:
            discriminator = (
                person["khau_tieu_doi"]
                or person["trung_doi"]
                or person["don_vi"]
                or "Chưa rõ đơn vị"
            )
            unique_suffix = person["id"][-6:]
            person["display_label"] = (
                f"{person['ho_ten']} — {person['trung_doi'] or 'Chưa rõ trung đội'}"
                f" / {discriminator} · #{unique_suffix}"
            )
        else:
            person["display_label"] = person["ho_ten"]

    if include_departed:
        return people
    return [person for person in people if not person["da_roi_don_vi"]]


def read_assignment_records(unit_code):
    _ensure_legacy_unit_data_split()
    _, assignments_path, _ = _unit_storage_paths(unit_code)
    code = _normalize_unit_code(unit_code)
    if not assignments_path.exists():
        return []
    records = _legacy_json_list(assignments_path, "gan_media_test.json")
    for assignment in records:
        assignment_unit = _stored_unit_code(assignment.get("unit_code"))
        if assignment_unit and assignment_unit != code:
            raise ValueError("Tệp media chứa assignment thuộc đơn vị khác.")
        for person in assignment.get("people", []):
            if isinstance(person, dict):
                person_unit = _stored_unit_code(person.get("unit_code"))
                if person_unit and person_unit != code:
                    raise ValueError("Tệp media chứa hồ sơ thuộc đơn vị khác.")
    return records


def load_drive_uploaded_person_ids(unit_code):
    uploaded_ids = set()
    for assignment in read_assignment_records(unit_code):
        people = assignment.get("people", [])
        if not isinstance(people, list):
            continue
        for person in people:
            if (
                isinstance(person, dict)
                and person.get("person_id")
                and (
                    person.get("drive_status") == "uploaded"
                    or person.get("drive_link")
                )
            ):
                uploaded_ids.add(str(person["person_id"]))
    return uploaded_ids


def write_assignment_records(records, unit_code):
    _ensure_legacy_unit_data_split()
    code = _normalize_unit_code(unit_code)
    _, assignments_path, _ = _unit_storage_paths(code)
    scoped_records = []
    for assignment in records:
        assignment_unit = _stored_unit_code(assignment.get("unit_code"))
        if assignment_unit and assignment_unit != code:
            raise ValueError("Không thể ghi assignment thuộc đơn vị khác.")
        scoped_assignment = dict(assignment)
        scoped_assignment["unit_code"] = code
        scoped_people = []
        for person in scoped_assignment.get("people", []):
            if not isinstance(person, dict):
                scoped_people.append(person)
                continue
            person_unit = _stored_unit_code(person.get("unit_code"))
            if person_unit and person_unit != code:
                raise ValueError("Không thể ghi media thuộc đơn vị khác.")
            scoped_person = dict(person)
            scoped_person["unit_code"] = code
            scoped_people.append(scoped_person)
        scoped_assignment["people"] = scoped_people
        scoped_records.append(scoped_assignment)
    _write_json_list(assignments_path, scoped_records)


def update_assignment_record(assignment_id, person_records, unit_code):
    with FILE_LOCK:
        records = read_assignment_records(unit_code)
        for record in records:
            if record.get("assignment_id") == assignment_id:
                record["people"] = person_records
                uploaded_count = sum(
                    person["drive_status"] == "uploaded" for person in person_records
                )
                if uploaded_count == len(person_records):
                    record["drive_status"] = "complete"
                elif uploaded_count:
                    record["drive_status"] = "partial"
                else:
                    record["drive_status"] = "failed"
                write_assignment_records(records, unit_code)
                return
        raise ValueError("Không tìm thấy bản ghi media cần cập nhật.")


ALLOWED_EXTENSIONS = {
    ".3gp", ".avi", ".bmp", ".gif", ".heic", ".heif", ".jpeg", ".jpg",
    ".m4v", ".mkv", ".mov", ".mp4", ".mpeg", ".mpg", ".png", ".tif",
    ".tiff", ".webm", ".webp",
}

app = Flask(__name__)
@app.route("/health")
def health():
    return "ok", 200
app.secret_key = _load_flask_secret_key()
app.config["SESSION_COOKIE_HTTPONLY"] = True
app.config["SESSION_COOKIE_SAMESITE"] = "Lax"
app.config["SESSION_COOKIE_SECURE"] = True
app.session_interface = ProxyAwareSessionInterface()


def _validate_drive_export_zip(archive):
    if not isinstance(archive, BytesIO) or archive.closed:
        raise ValueError("Bộ đệm ZIP không hợp lệ.")
    archive.seek(0, os.SEEK_END)
    if archive.tell() == 0:
        raise ValueError("Bộ đệm ZIP rỗng.")
    archive.seek(0)
    with zipfile.ZipFile(archive, mode="r") as bundle:
        entries = bundle.infolist()
        if not entries or not any(entry.file_size for entry in entries):
            raise ValueError("Gói ZIP không chứa tệp dữ liệu.")
        corrupt_entry = bundle.testzip()
        if corrupt_entry is not None:
            raise zipfile.BadZipFile(
                f"Tệp trong gói ZIP bị hỏng: {corrupt_entry}"
            )
    archive.seek(0)
    return archive


def _drive_export_zip_token_serializer():
    return URLSafeTimedSerializer(app.secret_key, salt="drive-export-zip")


def _store_drive_export_zip_job(unit_code, archive):
    now = time.time()
    job_id = secrets.token_urlsafe(24)
    archive_bytes = archive.getvalue()
    with DRIVE_EXPORT_ZIP_JOBS_LOCK:
        expired_job_ids = [
            existing_id
            for existing_id, job in DRIVE_EXPORT_ZIP_JOBS.items()
            if job["expires_at"] <= now
        ]
        for expired_job_id in expired_job_ids:
            DRIVE_EXPORT_ZIP_JOBS.pop(expired_job_id, None)
        if len(DRIVE_EXPORT_ZIP_JOBS) >= DRIVE_EXPORT_ZIP_JOB_MAX_COUNT:
            oldest_job_id = min(
                DRIVE_EXPORT_ZIP_JOBS,
                key=lambda existing_id: DRIVE_EXPORT_ZIP_JOBS[existing_id][
                    "expires_at"
                ],
            )
            DRIVE_EXPORT_ZIP_JOBS.pop(oldest_job_id, None)
        DRIVE_EXPORT_ZIP_JOBS[job_id] = {
            "unit_code": unit_code,
            "archive": archive_bytes,
            "expires_at": now + DRIVE_EXPORT_ZIP_JOB_TTL_SECONDS,
        }
    return _drive_export_zip_token_serializer().dumps(
        {"job_id": job_id, "unit_code": unit_code}
    )


def _load_drive_export_zip_job(token):
    try:
        token_data = _drive_export_zip_token_serializer().loads(
            token, max_age=DRIVE_EXPORT_ZIP_JOB_TTL_SECONDS
        )
    except BadSignature:
        return None
    if not isinstance(token_data, dict):
        return None
    job_id = token_data.get("job_id")
    unit_code = _stored_unit_code(token_data.get("unit_code"))
    if not isinstance(job_id, str) or not unit_code:
        return None
    now = time.time()
    with DRIVE_EXPORT_ZIP_JOBS_LOCK:
        job = DRIVE_EXPORT_ZIP_JOBS.get(job_id)
        if job is None:
            return None
        if job["expires_at"] <= now:
            DRIVE_EXPORT_ZIP_JOBS.pop(job_id, None)
            return None
        if job["unit_code"] != unit_code:
            return None
        archive = BytesIO(job["archive"])
    return unit_code, archive


UNIT_TOPBAR_STYLE = """
    .unit-topbar {
      display: flex; align-items: center; justify-content: space-between; gap: 12px;
      padding: 10px 14px; background: #f7f9f4; border: 1px solid #cbd4c3;
      border-radius: 12px; margin-bottom: 14px;
    }
    .unit-brand { display: flex; align-items: center; gap: 10px; }
    .unit-logo {
      width: 52px; height: 52px; object-fit: cover; border-radius: 12px;
      border: 1px solid #d1d5db; box-shadow: 0 2px 6px rgba(17, 24, 39, .14);
      flex-shrink: 0;
    }
    .unit-brand-copy { display: flex; flex-direction: column; gap: 3px; }
    .unit-title {
      font-size: 20px; font-weight: 800; color: #111827; line-height: 1.2;
    }
    .login-title {
      font-size: 25px; font-weight: 800; color: #111827; line-height: 1.2;
      letter-spacing: -0.01em;
    }
    .unit-code-badge {
      font-size: 13px; font-weight: 700; color: #4b5563;
      text-transform: lowercase; margin-top: 3px;
    }
"""

UNIT_TOPBAR_HTML = """<div class="unit-topbar{% if page == 'login' %} unit-topbar--login{% endif %}">
  <div class="unit-brand">
    <img class="unit-logo" src="{{ url_for('asset_file', filename='icon_nhatky.png') }}" alt="Nhật ký quân ngũ">
    <div>
      <div class="unit-title{% if page == 'login' %} login-title{% endif %}">Nhật ký quân ngũ</div>
      {% if page != 'login' %}
        <div class="unit-code-badge">{{ (current_unit_code or 'c16e5')|lower }}</div>
      {% endif %}
    </div>
  </div>
</div>"""

AUTH_PAGE = """<!doctype html>
<html lang="vi">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
  <meta name="theme-color" content="#2f5d3a">
  <link rel="manifest" href="/manifest.json">
  <link rel="icon" href="{{ url_for('asset_file', filename='icon_nhatky.png') }}">
  <link rel="apple-touch-icon" href="/assets/icon_nhatky.png">
  <title>{{ title }}</title>
  <style>
    :root { color-scheme: light; font-family: system-ui, -apple-system, "Segoe UI", sans-serif; }
    *, *::before, *::after { box-sizing: border-box; }
    body { margin: 0; background: #f5f7fb; color: #172033; }
    main { width: min(100%, 480px); margin: 0 auto; padding: 24px 16px; }
    h1 { margin: 4px 0 18px; font-size: 1.45rem; }
    p { line-height: 1.5; }
    label { display: block; margin: 14px 0 6px; font-weight: 650; }
    input { width: 100%; min-height: 48px; padding: 10px 12px; border: 1px solid #cbd3df; border-radius: 10px; font: inherit; font-size: 1rem; }
    button, .link-button { display: flex; width: 100%; min-height: 52px; align-items: center; justify-content: center; margin-top: 16px; padding: 10px 14px; border: 0; border-radius: 11px; background: #1769d2; color: white; font: inherit; font-weight: 700; text-align: center; text-decoration: none; cursor: pointer; }
    .secondary { border: 1px solid #1769d2; background: white; color: #1769d2; }
    .muted { color: #586477; font-size: .92rem; }
    .error { color: #b42332; }
    .success { color: #167447; }
    .unit-grid { display: grid; grid-template-columns: 1fr 1fr; gap: 0 12px; }
    .code { padding: 12px; border-radius: 10px; background: white; font-size: 1.1rem; font-weight: 700; overflow-wrap: anywhere; }
""" + UNIT_TOPBAR_STYLE + """
  </style>
</head>
<body>
<main>
""" + UNIT_TOPBAR_HTML + """
  {% if page == "login" %}
    <h1>Đăng nhập</h1>
        {% if error %}<p class="error" role="alert">{{ error }}</p>{% endif %}
    <form method="post" action="{{ url_for('login') }}">
      <label for="username">Tài khoản</label>
      <input id="username" name="username" autocomplete="username" required>
      <label for="password">Mật khẩu</label>
      <input id="password" name="password" type="password" autocomplete="current-password" required>
      <button type="submit">Đăng nhập</button>
    </form>
    <a class="link-button secondary" href="{{ url_for('register') }}">Tạo tài khoản mới</a>
  {% elif page == "register" %}
    <h1>Tạo tài khoản mới</h1>
    {% if error %}<p class="error" role="alert">{{ error }}</p>{% endif %}
    <form method="post" action="{{ url_for('register') }}">
      <label for="username">Tài khoản</label>
      <input id="username" name="username" autocomplete="username" minlength="3" maxlength="32" required>
      <p class="muted">Dùng 3–32 ký tự chữ, số hoặc dấu gạch dưới.</p>
      <label for="password">Mật khẩu</label>
      <input id="password" name="password" type="password" autocomplete="new-password" minlength="6" required>
      <label for="confirm_password">Nhập lại mật khẩu</label>
      <input id="confirm_password" name="confirm_password" type="password" autocomplete="new-password" minlength="6" required>
      <button type="submit">Tạo tài khoản</button>
    </form>
    <a class="link-button secondary" href="{{ url_for('login') }}">Quay lại đăng nhập</a>
  {% elif page == "unit" %}
    <h1>Khai báo đơn vị</h1>
    <p class="muted">Nhập mã đơn vị, ví dụ c16e5 hoặc c16d1e5f2.</p>
    {% if error %}<p class="error" role="alert">{{ error }}</p>{% endif %}
    <form method="post" action="{{ url_for('unit_setup') }}">
      <label for="unit_code">Mã đơn vị</label>
      <input id="unit_code" name="unit_code" value="{{ unit_code }}" required>
      <button type="submit">Lưu mã đơn vị</button>
    </form>
    <form method="post" action="{{ url_for('logout') }}"><button class="secondary" type="submit">Đăng xuất</button></form>
  {% elif page == "drive" %}
    <h1>Kết nối Google Drive</h1>
    <p>Mã đơn vị</p>
    <div class="code">{{ unit_code }}</div>
    <p class="muted">Bản kiểm thử giả lập, không thực hiện kết nối tới Google Drive.</p>
    {% if error %}<p class="error" role="alert">{{ error }}</p>{% endif %}
    <form method="post" action="{{ url_for('drive_setup') }}">
      <label for="folder_name">Tên thư mục cha trên Google Drive</label>
      <input id="folder_name" name="folder_name" list="folder_options" value="{{ folder_name }}" required>
      <label for="drive_root_id">ID thư mục gốc trên Drive (tùy chọn)</label>
      <input id="drive_root_id" name="drive_root_id" value="{{ drive_root_id }}">
      <datalist id="folder_options">
        <option value="{{ unit_code }}">
      </datalist>
      <button type="submit">Xác nhận kết nối Drive</button>
    </form>
    <form method="post" action="{{ url_for('logout') }}"><button class="secondary" type="submit">Đăng xuất</button></form>
  {% elif page == "options" %}
    <h1>Tùy chọn (Option)</h1>
    {% for category, message in get_flashed_messages(with_categories=true) %}
      <p class="{{ 'error' if category == 'error' else 'success' }}" role="status">{{ message }}</p>
    {% endfor %}
    {% if success %}<p class="success" role="status">{{ success }}</p>{% endif %}
    {% if error %}<p class="error" role="alert">{{ error }}</p>{% endif %}
    <p>Mã đơn vị hiện tại: <strong>{{ current_unit_code }}</strong></p>
    <form method="post" action="{{ url_for('options') }}">
      <label for="unit_code">Mã đơn vị</label>
      <input id="unit_code" name="unit_code" value="{{ unit_code }}" required>
      <h2>Thông tin Google Drive</h2>
      <p>Tên thư mục cha hiện tại: <strong>{{ current_folder_name }}</strong></p>
      <p class="muted">Lưu tên mới sẽ cập nhật kết nối Drive giả lập của tài khoản.</p>
      <label for="folder_name">Tên thư mục cha</label>
      <input id="folder_name" name="folder_name" value="{{ folder_name }}" required>
      <label for="drive_root_id">ID thư mục gốc trên Drive (tùy chọn)</label>
      <input id="drive_root_id" name="drive_root_id" value="{{ drive_root_id }}">
      <button type="submit">Lưu thay đổi</button>
    </form>
    <a class="link-button" href="{{ url_for('drive_connect') }}">Liên kết Gmail Google Drive cho đơn vị</a>
    <a class="link-button secondary" href="{{ url_for('index') }}">Quay lại</a>
  {% endif %}
</main>
</body>
</html>"""


def write_accounts(accounts):
    temporary_file = ACCOUNTS_FILE.with_name(
        f".{ACCOUNTS_FILE.name}.{uuid.uuid4().hex}.tmp"
    )
    try:
        temporary_file.write_text(
            json.dumps({"accounts": accounts}, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )
        os.replace(temporary_file, ACCOUNTS_FILE)
    finally:
        if temporary_file.exists():
            temporary_file.unlink()


def load_accounts():
    with ACCOUNT_LOCK:
        if ACCOUNTS_FILE.exists():
            data = json.loads(ACCOUNTS_FILE.read_text(encoding="utf-8"))
            if not isinstance(data, dict) or not isinstance(data.get("accounts"), dict):
                raise ValueError("accounts_test.json phải chứa một đối tượng accounts.")
            accounts = data["accounts"]
        else:
            accounts = {}

        if "c16" not in accounts:
            accounts["c16"] = {
                "password_hash": generate_password_hash("adminC16"),
                "unit": {"c": "16", "d": "", "e": "5", "f": ""},
                "unit_code": "c16e6",
                "drive_folder_name": "c16e6",
                "setup_step": "done",
            }
            write_accounts(accounts)
        return accounts


def save_account(username, account):
    with ACCOUNT_LOCK:
        accounts = load_accounts()
        accounts[username] = account
        write_accounts(accounts)


def _database_unit_bindings():
    if not DATABASE_FILE.is_file():
        return []
    connection = sqlite3.connect(
        f"{DATABASE_FILE.resolve().as_uri()}?mode=ro", uri=True
    )
    try:
        tables = connection.execute(
            "SELECT name FROM sqlite_master WHERE type = 'table'"
        ).fetchall()
        bindings = []
        registry_names = {
            "account",
            "accounts",
            "unit",
            "units",
            "don_vi",
            "tai_khoan",
        }
        for (table_name,) in tables:
            if str(table_name).casefold() not in registry_names:
                continue
            quoted_table = '"' + str(table_name).replace('"', '""') + '"'
            columns = {
                row[1].casefold(): row[1]
                for row in connection.execute(
                    f"PRAGMA table_info({quoted_table})"
                )
            }
            unit_column = next(
                (
                    columns[name]
                    for name in ("unit_code", "ma_don_vi", "don_vi")
                    if name in columns
                ),
                None,
            )
            root_column = columns.get("drive_root_id")
            if not unit_column and not root_column:
                continue
            unit_expression = (
                f'"{unit_column.replace(chr(34), chr(34) * 2)}"'
                if unit_column
                else "NULL"
            )
            root_expression = (
                f'"{root_column.replace(chr(34), chr(34) * 2)}"'
                if root_column
                else "NULL"
            )
            bindings.extend(
                connection.execute(
                    f"SELECT {unit_expression}, {root_expression} "
                    f"FROM {quoted_table}"
                ).fetchall()
            )
        return bindings
    finally:
        connection.close()


def _unit_code_in_use(unit_code, username=None):
    code = _normalize_unit_code(unit_code)
    accounts = load_accounts()
    if any(
        account_name != username
        and _stored_unit_code(account.get("unit_code")) == code
        for account_name, account in accounts.items()
    ):
        return True
    return any(
        _stored_unit_code(database_unit_code) == code
        for database_unit_code, _ in _database_unit_bindings()
    )


def _drive_root_in_use(drive_root_id, unit_code, username=None):
    root_id = str(drive_root_id or "").strip().casefold()
    code = _normalize_unit_code(unit_code)
    if not root_id:
        return False
    accounts = load_accounts()
    if any(
        account_name != username
        and str(account.get("drive_root_id") or "").strip().casefold() == root_id
        and _stored_unit_code(account.get("unit_code")) != code
        for account_name, account in accounts.items()
    ):
        return True
    return any(
        str(database_root_id or "").strip().casefold() == root_id
        and _stored_unit_code(database_unit_code) != code
        for database_unit_code, database_root_id in _database_unit_bindings()
    )


def _password_matches(account, password):
    stored_value = account.get("password_hash")
    if not isinstance(stored_value, str):
        stored_value = account.get("password")
    if not isinstance(stored_value, str):
        return False, False
    if stored_value.startswith(("scrypt:", "pbkdf2:")):
        try:
            return check_password_hash(stored_value, password), False
        except ValueError:
            return False, False
    matched = hmac.compare_digest(
        stored_value.encode("utf-8"), password.encode("utf-8")
    )
    return matched, matched


def _session_unit_code(account=None):
    unit_code = session.get("unit_code")
    if not unit_code and account is not None:
        unit_code = account.get("unit_code")
    return _normalize_unit_code(unit_code)


def signed_in_account():
    accounts = load_accounts()
    username = session.get("username")
    if not isinstance(username, str):
        return None
    account = accounts.get(username)
    if account is None:
        session.clear()
    else:
        unit_code = _stored_unit_code(account.get("unit_code"))
        if unit_code:
            session["unit_code"] = unit_code
        else:
            session.pop("unit_code", None)
    return account


def redirect_for_setup(account):
    step = account.get("setup_step")
    if step == "unit":
        return redirect(url_for("unit_setup"))
    if step == "drive":
        return redirect(url_for("drive_setup"))
    if step != "done":
        abort(500, description="Tài khoản có setup_step không hợp lệ.")
    return None


def render_auth_page(
    page, title, error=None, success=None, unit=None, unit_code="",
    current_unit_code="", folder_name="", current_folder_name="",
    drive_root_id="",
):
    unit_code = str(unit_code or "").strip().lower()
    current_unit_code = str(
        current_unit_code or unit_code or "c16e6"
    ).strip().lower()
    return render_template_string(
        AUTH_PAGE,
        page=page,
        title=title,
        error=error,
        success=success,
        unit=unit or {"c": "", "d": "", "e": "", "f": ""},
        unit_code=unit_code,
        current_unit_code=current_unit_code,
        folder_name=folder_name,
        current_folder_name=current_folder_name,
        drive_root_id=drive_root_id,
    )


PAGE = """<!doctype html>
<html lang="vi">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
  <meta name="theme-color" content="#2f5d3a">
  <link rel="manifest" href="/manifest.json">
  <link rel="icon" href="{{ url_for('asset_file', filename='icon_nhatky.png') }}">
  <link rel="apple-touch-icon" href="/assets/icon_nhatky.png">
  <title>Gán ảnh / video</title>
  <style>
    :root { color-scheme: light; font-family: system-ui, -apple-system, "Segoe UI", sans-serif; }
    *, *::before, *::after { box-sizing: border-box; }
    body { margin: 0; background: #f5f7fb; color: #172033; }
    main { width: min(100%, 560px); margin: 0 auto; padding: 18px 16px calc(28px + env(safe-area-inset-bottom)); }
    h1 { margin: 4px 0 16px; font-size: 1.45rem; }
    .topbar { display: block; }
    .topbar h1 { margin: 4px 0 10px; }
    .action-grid-2x2 {
      display: grid; width: 100%; grid-template-columns: repeat(2, minmax(0, 1fr));
      gap: 8px; margin-bottom: 14px; align-items: stretch;
    }
    .action-grid-2x2 > * { min-width: 0; }
    .action-grid-2x2 form { height: 100%; margin: 0; }
    .logout-button, .options-button {
      display: flex; min-height: 44px; align-items: center; justify-content: center;
      border: 1px solid #cbd5e1; border-radius: 12px; padding: 7px 8px;
      background: #ffffff; color: #111827; font: inherit; text-align: center;
      text-decoration: none; white-space: normal; line-height: 1.2;
    }
    .action-grid-2x2 form button { width: 100%; height: 100%; }
    .capture-actions { display: grid; grid-template-columns: 1fr 1fr; gap: 12px; }
    .capture-button, .submit-button {
      position: relative; display: flex; min-height: 62px; align-items: center; justify-content: center;
      border: 0; border-radius: 14px; color: white; font: inherit; font-size: 1.05rem;
      font-weight: 700; text-align: center; cursor: pointer; touch-action: manipulation;
    }
    .capture-button { background: #1769d2; }
    .capture-button.video { background: #b52e42; }
    .capture-button.library { grid-column: 1 / -1; background: #2f5d3a; min-height: 54px; font-size: 1rem; }
    .capture-button input { position: absolute; width: 1px; height: 1px; opacity: 0; }
    #videoPreview, #imagePreview { display: none; width: 100%; max-height: 55vh; margin-top: 16px; border-radius: 14px; background: #111; object-fit: contain; }
    section { margin-top: 22px; }
    h2 { margin: 0 0 10px; font-size: 1.08rem; }
    #search { width: 100%; min-height: 48px; padding: 10px 13px; border: 1px solid #cbd3df; border-radius: 11px; font: inherit; font-size: 1rem; }
    #people { display: grid; gap: 8px; max-height: 34vh; overflow-y: auto; margin-top: 10px; }
    .person { display: flex; min-height: 48px; align-items: center; gap: 12px; padding: 9px 12px; border: 1px solid #e0e5ed; border-radius: 11px; background: white; }
    .person input { width: 22px; height: 22px; accent-color: #1769d2; }
    .management { padding: 14px; border: 1px solid #dce3ed; border-radius: 14px; background: white; }
    .management form { margin-top: 16px; }
    .management input, .management select, .management textarea { width: 100%; min-height: 42px; padding: 8px 10px; border: 1px solid #cbd3df; border-radius: 8px; font: inherit; }
    #driveExportForm input[type="checkbox"] { width: 18px; min-height: 18px; height: 18px; margin: 0; padding: 0; border: 0; vertical-align: middle; }
    .management textarea { min-height: 72px; resize: vertical; }
    .management button { min-height: 40px; margin: 8px 0 0; padding: 8px 12px; border: 1px solid #1769d2; border-radius: 8px; background: #1769d2; color: white; font: inherit; font-weight: 650; cursor: pointer; }
    .management button.secondary { background: white; color: #1769d2; }
    .management-grid { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 8px 12px; }
    .management-grid label, .bulk-field { display: block; margin-top: 9px; font-weight: 600; }
    .management-grid label input, .management-grid label select, .management-grid label textarea { display: block; margin-top: 4px; font-weight: 400; }
    .checkbox-inline { display: flex !important; align-items: center; gap: 8px; margin-top: 10px !important; font-weight: 600 !important; }
    .checkbox-inline input[type="checkbox"] { width: 18px; min-height: 18px; height: 18px; margin: 0; }
    .bulk-fields { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 8px 12px; }
    .bulk-field > label { display: flex; align-items: center; gap: 6px; }
    .bulk-field > label input[type="checkbox"] { width: 18px; min-height: 18px; }
    .personnel-table-wrap { max-height: 32vh; overflow: auto; margin-top: 10px; }
    .personnel-table { width: 100%; border-collapse: collapse; font-size: .9rem; }
    .personnel-table td { padding: 7px 5px; border-bottom: 1px solid #e7ebf1; vertical-align: middle; }
    .personnel-table td:first-child { width: 34px; }
    .personnel-table td.row-actions { white-space: nowrap; text-align: right; }
    .personnel-table input[type="checkbox"] { width: 18px; min-height: 18px; }
    .small-button { min-height: 32px !important; margin: 0 !important; padding: 4px 8px !important; }
    .form-actions { display: flex; gap: 8px; }
    .notice { margin: 12px 0; padding: 10px 12px; border-radius: 8px; background: #eaf5ee; color: #167447; }
    .notice.error { background: #fff0f0; color: #b42332; }
    body.modal-open { overflow: hidden; }
    #personnelModal[hidden] { display: none; }
    #personnelModal { position: fixed; inset: 0; z-index: 1000; display: flex; align-items: center; justify-content: center; padding: 12px; background: rgba(15, 23, 42, .55); }
    .modal-panel { display: flex; width: min(940px, 100%); max-height: calc(100vh - 24px); flex-direction: column; overflow: hidden; margin: 0; border-radius: 16px; background: #f5f7fb; box-shadow: 0 24px 70px rgba(0, 0, 0, .25); }
    .modal-header { display: flex; align-items: center; justify-content: space-between; gap: 12px; padding: 14px 18px; border-bottom: 1px solid #dce3ed; background: white; }
    .modal-header h2 { margin: 0; font-size: 1.15rem; }
    .modal-header button { min-height: 36px; padding: 6px 10px; border: 1px solid #cbd3df; border-radius: 8px; background: white; color: #172033; font: inherit; cursor: pointer; }
    .modal-content { overflow-y: auto; padding: 14px; }
    .modal-content .management { margin: 0 0 14px; }
    .drive-export-panel { width: min(640px, 100%); }
    .drive-export-controls { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 10px; align-items: stretch; }
    .drive-export-controls label { display: flex; min-height: 44px; align-items: center; gap: 8px; margin: 0; font-weight: 600; }
    .drive-export-controls select { width: 100%; min-height: 44px; margin-top: 5px; }
    .drive-export-controls button { width: 100%; min-height: 44px; margin: 0; padding: 6px 4px; font-size: .9rem; white-space: nowrap; }
    #driveExportPeopleSearch { min-height: 44px; }
    #driveExportPeople { display: grid; max-height: 32vh; gap: 7px; overflow-y: auto; margin-top: 10px; }
    .drive-export-person { display: flex; min-height: 44px; align-items: center; gap: 10px; padding: 8px 10px; border: 1px solid #e0e5ed; border-radius: 9px; background: white; }
    .drive-export-person input { width: 20px !important; min-height: 20px !important; height: 20px; margin: 0; padding: 0; }
    .drive-export-person-info { display: grid; gap: 2px; }
    #driveExportModal[hidden] { display: none; }
    #driveExportModal { position: fixed; inset: 0; z-index: 1000; display: flex; align-items: center; justify-content: center; padding: 12px; background: rgba(15, 23, 42, .55); }
    .picker-filters { display: flex; flex-wrap: wrap; gap: 7px; margin: 10px 0; }
    .filter-button { min-height: 36px; padding: 6px 10px; border: 1px solid #cbd3df; border-radius: 999px; background: white; color: #172033; font: inherit; cursor: pointer; }
    .filter-button[aria-pressed="true"] { border-color: #1769d2; background: #e9f2ff; color: #1258ad; font-weight: 700; }
    .person-info { display: grid; gap: 2px; }
    .person-meta { color: #586477; font-size: .85rem; }
    .bulk-fields { align-items: start; }
    .bulk-field { min-width: 0; }
    .bulk-field select, .bulk-field input:not([type="checkbox"]), .bulk-field textarea { margin-top: 5px; }
    .table-name { overflow-wrap: anywhere; }
""" + UNIT_TOPBAR_STYLE + """
    @media (max-width: 600px) {
      .management-grid, .bulk-fields { grid-template-columns: 1fr; }
      .modal-panel { max-height: calc(100vh - 12px); }
      #personnelModal { padding: 6px; }
      #driveExportModal { padding: 6px; }
      .modal-header { padding: 12px; }
    }
    @media (max-width: 480px) {
      .action-grid-2x2 { width: 100%; }
    }
    .muted { color: #586477; font-size: .92rem; }
    .submit-button { width: 100%; margin-top: 20px; background: #167447; }
    .submit-button:disabled { background: #8b9690; cursor: not-allowed; }
    #status {
      min-height: 1.5em; margin: 10px 0 0; padding: 8px 10px;
      border-radius: 8px; background: #eef0f3; color: #586477;
    }
    #status:empty { display: none; }
    #status.has-selection:not(.error) { background: #245234; color: white; }
    #status.error { background: #fef2f2; color: #b42332; }
    .error { color: #b42332; }
    .success { color: #167447; }
    @media (max-width: 360px) {
      main { padding-right: 12px; padding-left: 12px; }
      .action-grid-2x2 .options-button, .action-grid-2x2 .logout-button {
        padding-right: 4px; padding-left: 4px; font-size: .875rem;
      }
      .capture-actions { grid-template-columns: 1fr; }
      .capture-button.library { grid-column: auto; }
    }
  </style>
</head>
<body>
<main>
""" + UNIT_TOPBAR_HTML + """
  {% for category, message in get_flashed_messages(with_categories=true) %}
    <p class="notice {{ 'error' if category == 'error' else '' }}" role="status">{{ message }}</p>
  {% endfor %}
  <div class="topbar">
    <h1>Gán ảnh / video</h1>
    <div class="action-grid-2x2">
      <button id="openDriveExportModal" class="options-button" type="button">Xuất QR</button>
      <button id="openPersonnelModal" class="options-button" type="button">Cập nhật thông tin</button>
      <a class="options-button" href="{{ url_for('options') }}">Tùy chọn</a>
      <form method="post" action="{{ url_for('logout') }}">
        <button class="logout-button" type="submit">Đăng xuất</button>
      </form>
    </div>
  </div>
  <div id="driveExportModal" hidden>
    <section class="modal-panel drive-export-panel" role="dialog" aria-modal="true" aria-labelledby="driveExportTitle">
      <header class="modal-header">
        <h2 id="driveExportTitle">Xuất link &amp; mã QR Google Drive</h2>
        <button id="closeDriveExportModal" class="secondary" type="button">Đóng</button>
      </header>
      <div class="modal-content">
        <section class="management">
          <p class="muted">QR dùng webViewLink trực tiếp từ Google Drive. Hồ sơ thiếu link hoặc lỗi quyền sẽ được liệt kê trong kết quả.</p>
          <form id="driveExportForm" method="post" target="_self" action="{{ url_for('export_drive_qr') }}">
            <div class="drive-export-controls">
              <div>
                <label for="driveExportScope">Phạm vi xuất</label>
                <select id="driveExportScope" name="scope_key" required>
                  <option value="unit_root">Thư mục cha đơn vị — {{ current_unit_code }}</option>
                  <option value="selected">Danh sách đã chọn</option>
                  {% if export_has_cbo %}<option value="cbo">C bộ</option>{% endif %}
                  {% for team in export_teams %}
                  <option value="team|{{ team }}">Trung đội — {{ team }}</option>
                  {% endfor %}
                  {% for team, squad in export_squads %}
                  <option value='squad|{{ [team, squad]|tojson }}'>Khẩu đội — {{ team }} / {{ squad }}</option>
                  {% endfor %}
                  {% for person in drive_export_people %}
                  <option value="person|{{ person.id }}">Cá nhân — {{ person.display_label }}</option>
                  {% endfor %}
                </select>
              </div>
              <label class="drive-export-access"><input type="checkbox" name="open_view_access" value="1"> Tự mở quyền xem</label>
              <button type="submit" name="export_format" value="print">Trang in A4</button>
              <button class="secondary" type="submit" name="export_format" value="zip">Gói gửi Zalo (.zip)</button>
            </div>
            <p id="driveExportSelectedCount" class="muted">Đã chọn 0</p>
            <p id="driveExportAccessHelp" class="muted" hidden>Với danh sách đã chọn, quyền xem được mở ở các thư mục nhóm duy nhất chứa những người được chọn; các hồ sơ khác trong cùng nhóm cũng có thể được xem.</p>
            <p id="driveExportFormError" class="error" role="status" hidden></p>
            <div id="driveExportSelectedIds"></div>
            <label for="driveExportPeopleSearch">Tìm đồng chí</label>
            <input id="driveExportPeopleSearch" type="search" placeholder="Tìm tên, Trung đội, Khẩu đội..." autocomplete="off">
            <div id="driveExportPeople" role="group" aria-label="Chọn đồng chí để xuất"></div>
          </form>
        </section>
      </div>
    </section>
  </div>
  <div id="personnelModal" hidden>
    <section class="modal-panel" role="dialog" aria-modal="true" aria-labelledby="personnelModalTitle">
      <header class="modal-header">
        <h2 id="personnelModalTitle">Cập nhật thông tin</h2>
        <button id="closePersonnelModal" class="secondary" type="button">Đóng</button>
      </header>
      <div class="modal-content">
        <section class="management" aria-label="Nạp hồ sơ từ Excel">
        <form method="post" action="{{ url_for('import_personnel') }}" enctype="multipart/form-data" onsubmit="return confirm('Excel sẽ cập nhật hồ sơ khớp, thêm người mới và giữ hồ sơ không có trong file. Tiếp tục?')">
        <h2>Nạp / cập nhật từ Excel</h2>
        <input type="file" name="excel_file" accept=".xlsx" required>
        <button type="submit">Nạp file .xlsx</button>
      </form>
        </section>
        <section class="management" aria-label="Thêm hoặc chỉnh sửa hồ sơ">
      <h2>Thêm mới / chỉnh sửa hồ sơ</h2>
      <button id="showPersonForm" type="button">Thêm mới hồ sơ</button>
      <form id="personForm" method="post" action="{{ url_for('save_personnel') }}" hidden>
        <input id="person_id" name="id" type="hidden">
        <div class="management-grid">
          <label>Họ và tên *<input id="field_ho_ten" name="ho_ten" required></label>
          <label>Trung đội<input id="field_trung_doi" name="trung_doi"></label>
          <label>Khẩu / tiểu đội<input id="field_khau_tieu_doi" name="khau_tieu_doi"></label>
          <label>Đơn vị<input id="field_don_vi" name="don_vi"></label>
          <label>Trạng thái
            <select id="field_trang_thai" name="trang_thai">
              {% for status in statuses %}<option value="{{ status }}">{{ status }}</option>{% endfor %}
            </select>
          </label>
          <label>Ngày rời đơn vị<input id="field_ngay_roi_don_vi" name="ngay_roi_don_vi" type="date"></label>
          <label>STT<input id="field_stt" name="stt" type="number" min="1"></label>
          <label>Ngày nhập ngũ<input id="field_nhap_ngu" name="nhap_ngu"></label>
          <label>Cấp bậc<input id="field_cap_bac" name="cap_bac"></label>
          <label>Chức vụ<input id="field_chuc_vu" name="chuc_vu"></label>
          <label>Ngày sinh<input id="field_ngay_sinh" name="ngay_sinh"></label>
          <label>Dân tộc<input id="field_dan_toc" name="dan_toc"></label>
          <label>Tôn giáo<input id="field_ton_giao" name="ton_giao"></label>
          <label>Văn hóa<input id="field_van_hoa" name="van_hoa"></label>
          <label>Đoàn / Đảng<input id="field_doan_dang" name="doan_dang"></label>
          <label>Họ tên cha<input id="field_ho_ten_cha" name="ho_ten_cha"></label>
          <label>Họ tên mẹ<input id="field_ho_ten_me" name="ho_ten_me"></label>
          <label>Địa chỉ<textarea id="field_dia_chi" name="dia_chi"></textarea></label>
          <label>Ngày về đơn vị<input id="field_ngay_ve_don_vi" name="ngay_ve_don_vi"></label>
          <label>Số điện thoại<input id="field_sdt" name="sdt" type="tel"></label>
          <label>Ghi chú<textarea id="field_ghi_chu" name="ghi_chu"></textarea></label>
        </div>
        <label class="checkbox-inline" id="overwriteDuplicateRow">
          <input id="overwrite_duplicate" name="overwrite_duplicate" type="checkbox" value="1">
          Nếu trùng họ tên trong đơn vị, ghi đè vào hồ sơ cũ (không tạo mã mới)
        </label>
        <label class="checkbox-inline" id="allowDuplicateRow">
          <input id="allow_duplicate" name="allow_duplicate" type="checkbox" value="1">
          Cho phép tạo hồ sơ mới dù trùng họ tên (chỉ dùng khi 2 người khác nhau)
        </label>
        <div class="form-actions">
          <button type="submit">Lưu hồ sơ</button>
          <button id="cancelPersonForm" class="secondary" type="button">Hủy</button>
        </div>
      </form>
        </section>

        <section class="management" aria-label="Cập nhật nhiều hồ sơ">
      <form id="bulkEditForm" method="post" action="{{ url_for('bulk_edit_personnel') }}">
        <h2>Cập nhật đồng loạt</h2>
        <p class="muted">Tích chọn hồ sơ cần sửa; đánh dấu từng trường muốn áp dụng. Giá trị trống sẽ xóa dữ liệu trường đó.</p>
        <div class="bulk-fields">
          <div class="bulk-field">
            <label><input type="checkbox" name="apply_trang_thai"> Trạng thái</label>
            <select name="trang_thai">
              <option value="">-- Chọn trạng thái --</option>
              {% for status in statuses %}<option value="{{ status }}">{{ status }}</option>{% endfor %}
            </select>
          </div>
          <div class="bulk-field">
            <label><input type="checkbox" name="apply_ngay_roi_don_vi"> Ngày rời đơn vị</label>
            <input name="ngay_roi_don_vi" type="date">
          </div>
          <div class="bulk-field">
            <label><input type="checkbox" name="apply_ghi_chu"> Ghi chú</label>
            <textarea name="ghi_chu"></textarea>
          </div>
          <div class="bulk-field">
            <label><input type="checkbox" name="apply_trung_doi"> Trung đội</label>
            <input name="trung_doi">
          </div>
          <div class="bulk-field">
            <label><input type="checkbox" name="apply_khau_tieu_doi"> Khẩu / tiểu đội</label>
            <input name="khau_tieu_doi">
          </div>
        </div>
        <div class="personnel-table-wrap">
          <table class="personnel-table">
            <tbody>
              {% for person in all_people %}
                <tr>
                  <td><input type="checkbox" name="person_ids" value="{{ person.id }}" aria-label="Chọn {{ person.display_label }}"></td>
                  <td>{{ person.display_label }}<br><span class="muted">{{ person.trang_thai }}{% if person.ngay_roi_don_vi %} · Rời: {{ person.ngay_roi_don_vi }}{% endif %}</span></td>
                  <td class="row-actions">
                    <button class="small-button edit-person" type="button" data-person-id="{{ person.id }}">Sửa</button>
                    <button class="small-button secondary delete-person" type="submit" form="deletePersonForm" name="person_id" value="{{ person.id }}" data-person-label="{{ person.display_label }}">Xóa</button>
                  </td>
                </tr>
              {% else %}
                <tr><td colspan="3" class="muted">Chưa có hồ sơ.</td></tr>
              {% endfor %}
            </tbody>
          </table>
        </div>
        <button type="submit">Áp dụng cho hồ sơ đã chọn</button>
      </form>
      <form id="deletePersonForm" method="post" action="{{ url_for('delete_personnel') }}" hidden></form>
        </section>
      </div>
    </section>
  </div>
  <div class="capture-actions">
    <label class="capture-button">
      Chụp ảnh
      <input id="imageCameraInput" type="file" accept="image/*" capture="environment">
    </label>
    <label class="capture-button video">
      Quay video
      <input id="videoCameraInput" type="file" accept="video/*" capture="environment">
    </label>
    <label class="capture-button library">
      Chọn ảnh / video từ thư viện
      <input id="libraryInput" type="file" accept="image/*,video/*">
    </label>
  </div>
  <video id="videoPreview" controls playsinline></video>
  <img id="imagePreview" alt="Ảnh vừa chụp">

  <section aria-labelledby="peopleHeading">
    <h2 id="peopleHeading">Chọn đồng chí</h2>
    <input id="search" type="search" placeholder="Tìm tên, đơn vị, trung đội, khẩu / tiểu đội..." autocomplete="off">
    <div class="picker-filters" role="group" aria-label="Lọc trạng thái">
      <button class="filter-button" type="button" data-person-filter="active" aria-pressed="true">Tất cả (đang công tác)</button>
      {% for status in statuses %}
        {% if status != "Công tác tại đơn vị" %}
          <button class="filter-button" type="button" data-person-filter="{{ status }}" aria-pressed="false">{{ status }}</button>
        {% endif %}
      {% endfor %}
      <button id="driveMediaFilter" class="filter-button" type="button" aria-pressed="false">Có ảnh/video trên Drive</button>
    </div>
    <div id="people"></div>
    <p class="muted" id="selectionCount">Đã chọn 0 người</p>
  </section>
  <button id="submitButton" class="submit-button" type="button" disabled aria-live="polite">
    Chưa có ảnh/video · Chưa chọn người
  </button>
  <p id="status" role="status" aria-live="polite"></p>
</main>
<script>
  const people = {{ people|tojson }};
  const allPeople = {{ all_people|tojson }};
  const driveExportPeople = {{ drive_export_people|tojson }};
  const dischargeStatus = {{ discharge_status|tojson }};
  const transferredStatus = {{ transferred_status|tojson }};
  const peopleList = document.getElementById("people");
  const search = document.getElementById("search");
  const driveExportPeopleList = document.getElementById("driveExportPeople");
  const driveExportSearch = document.getElementById("driveExportPeopleSearch");
  const imageCameraInput = document.getElementById("imageCameraInput");
  const videoCameraInput = document.getElementById("videoCameraInput");
  const libraryInput = document.getElementById("libraryInput");
  const fileInputs = [imageCameraInput, videoCameraInput, libraryInput].filter(Boolean);
  const imagePreview = document.getElementById("imagePreview");
  const videoPreview = document.getElementById("videoPreview");
  const submitButton = document.getElementById("submitButton");
  const status = document.getElementById("status");
  const driveExportForm = document.getElementById("driveExportForm");
  const driveExportScope = document.getElementById("driveExportScope");
  const driveExportSelectedIds = document.getElementById("driveExportSelectedIds");
  const driveExportSelectedCount = document.getElementById("driveExportSelectedCount");
  const driveExportAccessHelp = document.getElementById("driveExportAccessHelp");
  const driveExportFormError = document.getElementById("driveExportFormError");
  const driveExportModal = document.getElementById("driveExportModal");
  let selectedFile = null;
  let previewUrl = null;
  let isSaving = false;
  let selectedPersonFilter = "active";
  let onlyDriveMedia = false;
  const selectedPersonIds = new Set();
  const qrSelectedIds = new Set();

  function matchesPeopleFilters(person) {
    const query = search.value.trim().toLocaleLowerCase("vi");
    const searchText = [
      person.name,
      person.don_vi,
      person.trung_doi,
      person.khau_tieu_doi,
      person.display_label,
    ].join(" ").toLocaleLowerCase("vi");
    const matchesStatus = selectedPersonFilter === "active"
      ? !person.da_roi_don_vi
      : person.trang_thai === selectedPersonFilter
        || (
          selectedPersonFilter === dischargeStatus
          && person.da_roi_don_vi
          && person.trang_thai !== transferredStatus
        );
    return searchText.includes(query)
      && matchesStatus
      && (!onlyDriveMedia || person.has_drive_media);
  }

  function renderDriveExportPeople() {
    const query = driveExportSearch.value.trim().toLocaleLowerCase("vi");
    driveExportPeopleList.replaceChildren();
    const filteredPeople = driveExportPeople.filter(person => [
      person.display_label,
      person.don_vi,
      person.trung_doi,
      person.khau_tieu_doi,
    ].join(" ").toLocaleLowerCase("vi").includes(query));
    filteredPeople.forEach(person => {
      const label = document.createElement("label");
      label.className = "drive-export-person";
      const checkbox = document.createElement("input");
      checkbox.type = "checkbox";
      checkbox.value = person.id;
      checkbox.checked = qrSelectedIds.has(person.id);
      checkbox.disabled = person.da_roi_don_vi;
      checkbox.dataset.driveExportPerson = "";
      checkbox.addEventListener("change", event => {
        if (event.target.checked) {
          qrSelectedIds.add(event.target.value);
          driveExportScope.value = "selected";
        } else {
          qrSelectedIds.delete(event.target.value);
        }
        updateDriveExportSelectionCount();
      });
      const info = document.createElement("span");
      info.className = "drive-export-person-info";
      const name = document.createElement("span");
      name.textContent = person.display_label;
      const group = document.createElement("small");
      group.className = "person-meta";
      group.textContent = [person.trung_doi, person.khau_tieu_doi].filter(Boolean).join(" · ");
      info.append(name, group);
      label.append(checkbox, info);
      driveExportPeopleList.append(label);
    });
    if (!filteredPeople.length) {
      const empty = document.createElement("p");
      empty.className = "muted";
      empty.textContent = "Không tìm thấy đồng chí phù hợp.";
      driveExportPeopleList.append(empty);
    }
  }

  function updateDriveExportSelectionCount() {
    const selectedOption = [...driveExportScope.options].find(
      option => option.value === "selected"
    );
    selectedOption.textContent = `Danh sách đã chọn (${qrSelectedIds.size})`;
    driveExportSelectedCount.textContent = `Đã chọn ${qrSelectedIds.size}`;
    driveExportAccessHelp.hidden = driveExportScope.value !== "selected";
    if (qrSelectedIds.size > 0) driveExportFormError.hidden = true;
  }

  function resetDriveExportSelection() {
    qrSelectedIds.clear();
    driveExportSelectedIds.replaceChildren();
    driveExportFormError.hidden = true;
    renderDriveExportPeople();
    updateDriveExportSelectionCount();
  }

  function updateSubmitState() {
    const hasInputFile = fileInputs.some(input => input.files && input.files[0]);
    const hasFile = Boolean(
      selectedFile &&
      hasInputFile &&
      (selectedFile.type.startsWith("image/") || selectedFile.type.startsWith("video/"))
    );
    const selectedCount = selectedPersonIds.size;
    const canSubmit = hasFile && selectedCount > 0;
    status.classList.toggle("has-selection", hasFile || selectedCount > 0);

    submitButton.disabled = !canSubmit || isSaving;
    if (!hasFile && selectedCount === 0) {
      submitButton.textContent = "Chưa có ảnh/video · Chưa chọn người";
    } else if (!hasFile) {
      submitButton.textContent = "Chưa có ảnh/video";
    } else if (selectedCount === 0) {
      submitButton.textContent = "Chưa chọn người";
    } else {
      submitButton.textContent = `Xác nhận gán (${selectedCount} người)`;
    }
  }

  function renderPeople() {
    peopleList.replaceChildren();
    const filteredPeople = people.filter(matchesPeopleFilters);
    filteredPeople.forEach(person => {
        const label = document.createElement("label");
        label.className = "person";
        const checkbox = document.createElement("input");
        checkbox.type = "checkbox";
        checkbox.value = person.id;
        checkbox.disabled = person.da_roi_don_vi;
        checkbox.checked = selectedPersonIds.has(person.id);
        checkbox.addEventListener("change", updateSelection);
        const info = document.createElement("span");
        info.className = "person-info";
        const text = document.createElement("span");
        text.textContent = person.display_label;
        const meta = document.createElement("small");
        meta.className = "person-meta";
        meta.textContent = [
          person.trang_thai,
          person.don_vi,
          person.trung_doi,
          person.khau_tieu_doi,
          person.has_drive_media ? "Có media Drive" : "",
          person.da_roi_don_vi ? "Chỉ xem" : "",
        ].filter(Boolean).join(" · ");
        info.append(text, meta);
        label.append(checkbox, info);
        peopleList.append(label);
      });
    if (!filteredPeople.length) {
      const empty = document.createElement("p");
      empty.className = "muted";
      empty.textContent = "Không tìm thấy hồ sơ phù hợp.";
      peopleList.append(empty);
    }
  }

  function updateSelection(event) {
    if (event) {
      if (event.target.checked) selectedPersonIds.add(event.target.value);
      else selectedPersonIds.delete(event.target.value);
    }
    document.getElementById("selectionCount").textContent = `Đã chọn ${selectedPersonIds.size} người`;
    document.querySelectorAll('#people input[type="checkbox"]').forEach(checkbox => {
      checkbox.checked = selectedPersonIds.has(checkbox.value);
    });
    updateSubmitState();
  }

  function setFile(file, sourceInput) {
    if (!file) {
      updateSubmitState();
      return;
    }
    selectedFile = file;
    fileInputs.forEach(input => {
      if (input !== sourceInput) input.value = "";
    });
    if (previewUrl) URL.revokeObjectURL(previewUrl);
    previewUrl = URL.createObjectURL(file);
    const isVideo = file.type.startsWith("video/");
    imagePreview.style.display = isVideo ? "none" : "block";
    videoPreview.style.display = isVideo ? "block" : "none";
    if (isVideo) {
      videoPreview.src = previewUrl;
      imagePreview.removeAttribute("src");
    } else {
      imagePreview.src = previewUrl;
      videoPreview.removeAttribute("src");
      videoPreview.load();
    }
    status.textContent = "";
    status.className = "";
    updateSubmitState();
  }

  fileInputs.forEach(input => {
    input.addEventListener("change", () => setFile(input.files[0], input));
  });
  function resetAssignmentState() {
    selectedFile = null;
    fileInputs.forEach(input => {
      input.value = "";
    });
    selectedPersonIds.clear();
    renderPeople();
    updateSelection();
    if (previewUrl) URL.revokeObjectURL(previewUrl);
    previewUrl = null;
    videoPreview.pause();
    imagePreview.removeAttribute("src");
    videoPreview.removeAttribute("src");
    videoPreview.load();
    imagePreview.style.display = "none";
    videoPreview.style.display = "none";
  }

  function updateSearchResults() {
    renderPeople();
    updateSubmitState();
  }
  search.addEventListener("input", updateSearchResults);
  search.addEventListener("search", updateSearchResults);
  driveExportSearch.addEventListener("input", renderDriveExportPeople);
  document.querySelectorAll("[data-person-filter]").forEach(button => {
    button.addEventListener("click", () => {
      selectedPersonFilter = button.dataset.personFilter;
      document.querySelectorAll("[data-person-filter]").forEach(filterButton => {
        filterButton.setAttribute(
          "aria-pressed",
          String(filterButton === button)
        );
      });
      renderPeople();
      updateSubmitState();
    });
  });
  const driveMediaFilter = document.getElementById("driveMediaFilter");
  driveMediaFilter.addEventListener("click", () => {
    onlyDriveMedia = !onlyDriveMedia;
    driveMediaFilter.setAttribute("aria-pressed", String(onlyDriveMedia));
    renderPeople();
    updateSubmitState();
  });
  driveExportScope.addEventListener("change", updateDriveExportSelectionCount);
  driveExportForm.addEventListener("submit", event => {
    driveExportSelectedIds.replaceChildren();
    if (driveExportScope.value !== "selected") {
      window.setTimeout(resetDriveExportSelection, 1000);
      return;
    }
    if (qrSelectedIds.size === 0) {
      event.preventDefault();
      driveExportFormError.textContent = "Hãy tích chọn ít nhất một đồng chí trong danh sách.";
      driveExportFormError.hidden = false;
      return;
    }
    qrSelectedIds.forEach(personId => {
      const input = document.createElement("input");
      input.type = "hidden";
      input.name = "soldier_ids";
      input.value = personId;
      driveExportSelectedIds.append(input);
    });
    window.setTimeout(resetDriveExportSelection, 1000);
  });
  window.addEventListener("pageshow", event => {
    const navigation = performance.getEntriesByType("navigation")[0];
    if (event.persisted || (navigation && navigation.type === "back_forward")) {
      window.setTimeout(resetDriveExportSelection, 1000);
    }
  });

  const personnelModal = document.getElementById("personnelModal");
  function closePersonnelModal() {
    personnelModal.hidden = true;
    document.body.classList.remove("modal-open");
  }
  document.getElementById("openPersonnelModal").addEventListener("click", () => {
    personnelModal.hidden = false;
    document.body.classList.add("modal-open");
  });
  document.getElementById("closePersonnelModal").addEventListener("click", closePersonnelModal);
  personnelModal.addEventListener("click", event => {
    if (event.target === personnelModal) closePersonnelModal();
  });
  document.addEventListener("keydown", event => {
    if (event.key === "Escape") {
      if (!personnelModal.hidden) closePersonnelModal();
      if (!driveExportModal.hidden) closeDriveExportModal();
    }
  });
  function closeDriveExportModal() {
    driveExportModal.hidden = true;
    document.body.classList.remove("modal-open");
  }
  document.getElementById("openDriveExportModal").addEventListener("click", () => {
    renderDriveExportPeople();
    updateDriveExportSelectionCount();
    driveExportModal.hidden = false;
    document.body.classList.add("modal-open");
  });
  document.getElementById("closeDriveExportModal").addEventListener("click", closeDriveExportModal);
  driveExportModal.addEventListener("click", event => {
    if (event.target === driveExportModal) closeDriveExportModal();
  });

  const personForm = document.getElementById("personForm");
  const personFields = {{ personnel_fields|tojson }};
  const overwriteDuplicateRow = document.getElementById("overwriteDuplicateRow");
  const allowDuplicateRow = document.getElementById("allowDuplicateRow");
  const overwriteDuplicateInput = document.getElementById("overwrite_duplicate");
  const allowDuplicateInput = document.getElementById("allow_duplicate");
  overwriteDuplicateInput.addEventListener("change", () => {
    if (overwriteDuplicateInput.checked) allowDuplicateInput.checked = false;
  });
  allowDuplicateInput.addEventListener("change", () => {
    if (allowDuplicateInput.checked) overwriteDuplicateInput.checked = false;
  });
  function formDate(value) {
    const match = String(value || "").match(/^(\\d{2})\\/(\\d{2})\\/(\\d{4})$/);
    if (match) return `${match[3]}-${match[2]}-${match[1]}`;
    return /^\\d{4}-\\d{2}-\\d{2}$/.test(value) ? value : "";
  }
  function showPersonForm(person) {
    personForm.reset();
    personForm.hidden = false;
    document.getElementById("person_id").value = person ? person.id : "";
    const isEditing = Boolean(person);
    overwriteDuplicateRow.hidden = isEditing;
    allowDuplicateRow.hidden = isEditing;
    personFields.forEach(field => {
      const input = document.getElementById(`field_${field}`);
      if (!input) return;
      input.value = field === "ngay_roi_don_vi"
        ? formDate(person && person[field])
        : (person && person[field]) || "";
    });
    document.getElementById("showPersonForm").textContent = isEditing
      ? "Đang chỉnh sửa hồ sơ"
      : "Thêm mới hồ sơ";
    personForm.scrollIntoView({ behavior: "smooth", block: "start" });
  }
  document.getElementById("showPersonForm").addEventListener("click", () => showPersonForm(null));
  document.getElementById("cancelPersonForm").addEventListener("click", () => {
    personForm.reset();
    personForm.hidden = true;
  });
  document.querySelectorAll(".edit-person").forEach(button => {
    button.addEventListener("click", () => {
      const person = allPeople.find(item => item.id === button.dataset.personId);
      if (person) showPersonForm(person);
    });
  });
  document.querySelectorAll(".delete-person").forEach(button => {
    button.addEventListener("click", event => {
      const label = button.dataset.personLabel || "hồ sơ này";
      if (!window.confirm(`Xóa hồ sơ "${label}" khỏi danh sách? Thao tác này không xóa file trên Google Drive.`)) {
        event.preventDefault();
      }
    });
  });

  async function compressImageFile(file, maxEdge = 1280, quality = 0.75) {
    if (!file || !file.type.startsWith("image/")) return file;
    const img = new Image();
    const url = URL.createObjectURL(file);
    try {
      await new Promise((resolve, reject) => {
        img.onload = resolve;
        img.onerror = reject;
        img.src = url;
      });
      const ratio = Math.min(1, maxEdge / Math.max(img.width, img.height));
      const canvas = document.createElement("canvas");
      canvas.width = Math.max(1, Math.round(img.width * ratio));
      canvas.height = Math.max(1, Math.round(img.height * ratio));
      const ctx = canvas.getContext("2d");
      ctx.drawImage(img, 0, 0, canvas.width, canvas.height);
      const blob = await new Promise(resolve =>
        canvas.toBlob(resolve, "image/jpeg", quality)
      );
      if (!blob || blob.size >= file.size) return file;
      const baseName = (file.name || "photo").replace(/\.[^.]+$/, "");
      return new File([blob], `${baseName}.jpg`, { type: "image/jpeg" });
    } catch {
      return file;
    } finally {
      URL.revokeObjectURL(url);
    }
  }
  submitButton.addEventListener("click", async () => {
    if (!selectedFile || selectedPersonIds.size === 0 || isSaving) return;
    isSaving = true;
    let shouldResetAfterSave = false;
    updateSubmitState();
    status.textContent = "Đang lưu...";
    status.className = "muted";
    const uploadFile = await compressImageFile(selectedFile);
    const formData = new FormData();
    formData.append("media", uploadFile);
    selectedPersonIds.forEach(personId => formData.append("people", personId));
    try {
      const response = await fetch("/assign", { method: "POST", body: formData });
      const result = await response.json();
      shouldResetAfterSave = Boolean(result.saved_locally);
      if (!response.ok && !result.saved_locally) {
        throw new Error(result.error || "Không thể lưu tệp.");
      }
      if (!response.ok) {
        status.textContent = result.error || "Đã lưu cục bộ nhưng không thể ghi kết quả Drive.";
        status.className = "error";
        return;
      }
      const driveErrors = result.drive_errors || [];
      if (driveErrors.length) {
        const errors = driveErrors
          .map(item => `${item.name}: ${item.error}`).join("; ");
        status.textContent = `Đã lưu ${result.filename} cục bộ; Drive tải ${result.drive_uploaded}/${result.drive_total} người. Lỗi: ${errors}`;
        status.className = "error";
      } else {
        status.textContent = `Đã lưu ${result.filename} và tải lên Drive cho ${result.drive_total} người.`;
        status.className = "success";
      }
    } catch (error) {
      status.textContent = error.message || "Đã xảy ra lỗi khi lưu.";
      status.className = "error";
    } finally {
      if (shouldResetAfterSave) {
        await new Promise(resolve => window.setTimeout(resolve, 1000));
        resetAssignmentState();
      }
      isSaving = false;
      updateSubmitState();
    }
  });

  renderPeople();
  renderDriveExportPeople();
  updateSelection();
  updateSubmitState();
</script>
</body>
</html>"""


DRIVE_QR_PRINT_PAGE = """<!doctype html>
<html lang="vi">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>QR Google Drive — {{ scope_label }}</title>
  <style>
    @page { size: A4; margin: 12mm; }
    body { margin: 0; color: #111827; font: 14px Arial, sans-serif; }
    h1 { margin: 0 0 8px; font-size: 20px; }
    .intro { margin: 0 0 12px; }
    .warnings { margin: 0 0 12px; color: #a3212d; }
    .warnings details { margin-top: 4px; }
    .cards { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 8mm; }
    .card { display: flex; min-height: 53mm; align-items: center; gap: 5mm; padding: 5mm; border: 1px dashed #9ca3af; border-radius: 3mm; break-inside: avoid; }
    .card img { width: 42mm; height: 42mm; object-fit: contain; }
    .card-copy { min-width: 0; overflow-wrap: anywhere; }
    .card-copy strong { display: block; margin-bottom: 5px; font-size: 16px; }
    .card-copy a { color: #1d4ed8; font-size: 11px; }
    .empty { color: #4b5563; }
    .actions { margin: 0 0 16px; }
    @media print {
      .actions, .warnings, .no-print { display: none !important; }
    }
  </style>
</head>
<body>
  <div class="actions"><button type="button" onclick="window.print()">In trang A4</button></div>
  <h1>Mã QR Google Drive — {{ scope_label }}</h1>
  <p class="intro">Liên kết trên thẻ là webViewLink trực tiếp từ Google Drive.</p>
  {% if warnings %}
  <section class="warnings" aria-label="Cảnh báo">
    <strong>Cảnh báo: {{ warnings|length }} mục cần chú ý.</strong>
    <details class="no-print">
      <summary>Xem chi tiết</summary>
      <ul>{% for warning in warnings %}<li>{{ warning }}</li>{% endfor %}</ul>
    </details>
  </section>
  {% endif %}
  {% if items %}
  <div class="cards">
    {% for item in items %}
    <article class="card">
      <img src="data:image/png;base64,{{ item.qr_base64 }}" alt="Mã QR {{ item.name }}">
      <div class="card-copy">
        <strong>{{ item.name }}</strong>
        <div>{{ item.unit }}</div>
        <a href="{{ item.link }}">{{ item.link }}</a>
      </div>
    </article>
    {% endfor %}
  </div>
  {% else %}
  <p class="empty">Không có hồ sơ nào trong phạm vi đã chọn có link Drive để tạo mã QR.</p>
  {% endif %}
</body>
</html>"""


@app.get("/")
def index():
    account = signed_in_account()
    if account is None:
        return redirect(url_for("login"))
    setup_response = redirect_for_setup(account)
    if setup_response is not None:
        return setup_response
    current_unit_code = _session_unit_code(account)
    people = load_personnel(
        include_departed=True, unit_code=current_unit_code
    )
    uploaded_ids = load_drive_uploaded_person_ids(current_unit_code)
    for person in people:
        person["has_drive_media"] = person["id"] in uploaded_ids
    drive_export_people = [
        person
        for person in people
        if str(person.get("don_vi") or current_unit_code).strip().casefold()
        == current_unit_code.casefold()
    ]
    export_teams = sorted(
        {
            person["trung_doi"].strip()
            for person in drive_export_people
            if person["trung_doi"].strip() and not _is_cbo_group(person["trung_doi"])
        },
        key=str.casefold,
    )
    export_squads = sorted(
        {
            (person["trung_doi"].strip(), person["khau_tieu_doi"].strip())
            for person in drive_export_people
            if person["khau_tieu_doi"].strip()
            and not _is_cbo_group(person["trung_doi"])
        },
        key=lambda group: (group[0].casefold(), group[1].casefold()),
    )
    return render_template_string(
        PAGE,
        people=people,
        all_people=people,
        drive_export_people=drive_export_people,
        export_teams=export_teams,
        export_squads=export_squads,
        export_has_cbo=any(
            _is_cbo_group(person["trung_doi"]) for person in drive_export_people
        ),
        statuses=ALL_STATUSES,
        personnel_fields=PERSONNEL_FIELDS,
        discharge_status="Đã xuất ngũ",
        transferred_status="Điều chuyển đơn vị",
        current_unit_code=current_unit_code,
    )


@app.get("/assets/<path:filename>")
def asset_file(filename):
    return send_from_directory(BASE_DIR / "assets", filename)


@app.get("/manifest.json")
def manifest():
    return jsonify({
        "name": "Nhật ký quân ngũ",
        "short_name": "Nhật ký quân ngũ",
        "start_url": "/",
        "display": "standalone",
        "background_color": "#f8fafc",
        "theme_color": "#2f5d3a",
        "icons": [
            {
                "src": "/assets/icon_nhatky.png",
                "sizes": "192x192",
                "type": "image/png",
            },
            {
                "src": "/assets/icon_nhatky.png",
                "sizes": "512x512",
                "type": "image/png",
            },
        ],
    })


def _personnel_action_context():
    account = signed_in_account()
    if account is None:
        return None, redirect(url_for("login"))
    setup_response = redirect_for_setup(account)
    if setup_response is not None:
        return None, setup_response
    return account, None


def _form_date(value):
    value = str(value or "").strip()
    if not value:
        return ""
    for date_format in ("%Y-%m-%d", "%d/%m/%Y"):
        try:
            return datetime.strptime(value, date_format).strftime("%d/%m/%Y")
        except ValueError:
            continue
    raise ValueError("Ngày rời đơn vị không hợp lệ.")


def _move_members_to_departed(account, transitions):
    failures = []
    unit_code = _session_unit_code(account)
    for previous in transitions:
        try:
            result = move_member_to_departed_folder(
                unit_code,
                previous.get("trung_doi"),
                previous.get("khau_tieu_doi"),
                previous.get("drive_folder_name") or previous.get("ho_ten"),
            )
            if not result.get("moved"):
                reason = str(result.get("reason") or "")
                if "Không tìm thấy thư mục nguồn" not in reason and "không thay đổi" not in reason:
                    failures.append(
                        f"{previous.get('ho_ten', 'Hồ sơ')}: "
                        f"{reason or 'Không chuyển được thư mục Drive.'}"
                    )
        except (DriveHelperError, OSError, ValueError) as error:
            app.logger.exception(
                "Không thể chuyển thư mục Drive của %s",
                previous.get("ho_ten", "hồ sơ"),
            )
            failures.append(f"{previous.get('ho_ten', 'Hồ sơ')}: {error}")
    return failures


def _move_members_to_new_groups(account, transitions):
    moved_count = 0
    failures = []
    session_unit_code = _session_unit_code(account)
    for previous, updated in transitions:
        unit_code = session_unit_code
        old_path = build_drive_folder_path(
            unit_code,
            previous.get("trung_doi"),
            previous.get("khau_tieu_doi"),
            previous.get("drive_folder_name") or previous.get("ho_ten"),
            departed=previous.get("da_roi_don_vi", False),
        )
        new_path = build_drive_folder_path(
            updated.get("don_vi") or unit_code,
            updated.get("trung_doi"),
            updated.get("khau_tieu_doi"),
            updated.get("drive_folder_name") or updated.get("ho_ten"),
            departed=updated.get("da_roi_don_vi", False),
        )
        if old_path == new_path:
            continue
        try:
            result = move_member_folder(old_path, new_path)
            if result.get("moved"):
                moved_count += 1
            else:
                reason = str(result.get("reason") or "")
                if "Không tìm thấy thư mục nguồn" not in reason and "không thay đổi" not in reason:
                    failures.append(
                        f"{updated.get('ho_ten', 'Hồ sơ')}: "
                        f"{reason or 'Không chuyển được thư mục Drive.'}"
                    )
        except (DriveHelperError, OSError, ValueError) as error:
            app.logger.exception(
                "Không thể dời thư mục Drive của %s",
                updated.get("ho_ten", "hồ sơ"),
            )
            failures.append(f"{updated.get('ho_ten', 'Hồ sơ')}: {error}")
    return moved_count, failures


def _resolve_unit_drive_service(unit_code):
    code = _normalize_unit_code(unit_code)
    try:
        return get_drive_service_for_unit(code)
    except DriveHelperError as oauth_error:
        try:
            return get_drive_service()
        except DriveHelperError:
            raise oauth_error


def _get_cached_drive_resources(unit_code):
    global DRIVE_FOLDER_CACHE_EXPIRES_AT, DRIVE_CACHE_GENERATION
    code = _normalize_unit_code(unit_code)
    with DRIVE_CACHE_LOCK:
        now = time.monotonic()
        entry = DRIVE_SERVICE_CACHE_BY_UNIT.get(code)
        if entry is None or entry["expires_at"] <= now:
            service = _resolve_unit_drive_service(code)
            entry = {
                "service": service,
                "expires_at": now + DRIVE_CACHE_TTL_SECONDS,
            }
            DRIVE_SERVICE_CACHE_BY_UNIT[code] = entry
            DRIVE_FOLDER_CACHE[code] = {}
            DRIVE_FOLDER_CACHE_EXPIRES_AT[code] = now + DRIVE_CACHE_TTL_SECONDS
            DRIVE_CACHE_GENERATION[code] = DRIVE_CACHE_GENERATION.get(code, 0) + 1
        elif DRIVE_FOLDER_CACHE_EXPIRES_AT.get(code, 0.0) <= now:
            DRIVE_FOLDER_CACHE[code] = {}
            DRIVE_FOLDER_CACHE_EXPIRES_AT[code] = now + DRIVE_CACHE_TTL_SECONDS
            DRIVE_CACHE_GENERATION[code] = DRIVE_CACHE_GENERATION.get(code, 0) + 1
        DRIVE_SERVICE_CACHE["service"] = entry["service"]
        DRIVE_SERVICE_CACHE["expires_at"] = entry["expires_at"]
        return (
            entry["service"],
            dict(DRIVE_FOLDER_CACHE.get(code, {})),
            DRIVE_CACHE_GENERATION[code],
        )


def _invalidate_drive_cache(unit_code=None):
    global DRIVE_FOLDER_CACHE_EXPIRES_AT, DRIVE_CACHE_GENERATION
    with DRIVE_CACHE_LOCK:
        if unit_code is None:
            DRIVE_SERVICE_CACHE["service"] = None
            DRIVE_SERVICE_CACHE["expires_at"] = 0.0
            DRIVE_SERVICE_CACHE_BY_UNIT.clear()
            DRIVE_FOLDER_CACHE.clear()
            DRIVE_FOLDER_CACHE_EXPIRES_AT.clear()
            for cached_unit in list(DRIVE_CACHE_GENERATION):
                DRIVE_CACHE_GENERATION[cached_unit] += 1
        else:
            code = _normalize_unit_code(unit_code)
            DRIVE_SERVICE_CACHE_BY_UNIT.pop(code, None)
            DRIVE_FOLDER_CACHE.pop(code, None)
            DRIVE_FOLDER_CACHE_EXPIRES_AT.pop(code, None)
            DRIVE_CACHE_GENERATION[code] = DRIVE_CACHE_GENERATION.get(code, 0) + 1


def _save_drive_folder_cache(unit_code, folder_cache, generation):
    code = _normalize_unit_code(unit_code)
    with DRIVE_CACHE_LOCK:
        if generation == DRIVE_CACHE_GENERATION.get(code):
            DRIVE_FOLDER_CACHE.setdefault(code, {}).update(folder_cache)
            DRIVE_FOLDER_CACHE_EXPIRES_AT[code] = (
                time.monotonic() + DRIVE_CACHE_TTL_SECONDS
            )


def _is_cbo_group(value):
    normalized = re.sub(r"\s+", "", str(value or "").casefold())
    return normalized in {"cbộ", "cbo"}


def _resolve_drive_export_scope(scope_key, people, unit_code, soldier_ids=None):
    unit_people = [
        person
        for person in people
        if str(person.get("don_vi") or unit_code).strip().casefold()
        == unit_code.casefold()
    ]
    scope_value, separator, target_value = str(scope_key or "").partition("|")
    if scope_key in {"unit", "unit_root"}:
        scope, label = "unit_root", f"Thư mục cha đơn vị — {unit_code}"
        targets = unit_people
    elif scope_key == "cbo":
        scope, label = "cbo", "C bộ"
        targets = [person for person in unit_people if _is_cbo_group(person["trung_doi"])]
    elif scope_key == "selected":
        scope = "selected"
        selected_ids = list(dict.fromkeys(
            str(person_id).strip()
            for person_id in (soldier_ids or [])
            if str(person_id).strip()
        ))
        people_by_id = {person["id"]: person for person in unit_people}
        targets = [people_by_id[person_id] for person_id in selected_ids if person_id in people_by_id]
        if not selected_ids:
            raise DriveExportSelectionError("Chưa tích chọn đồng chí trong danh sách.")
        label = f"Danh sách đã chọn — {len(targets)} đồng chí"
    elif separator and scope_value == "team":
        scope = "team"
        target_value = target_value.strip()
        targets = [
            person for person in unit_people
            if not _is_cbo_group(person["trung_doi"])
            and person["trung_doi"].strip().casefold() == target_value.casefold()
        ]
        label = f"Trung đội — {target_value}"
    elif separator and scope_value == "squad":
        scope = "squad"
        try:
            target_team, target_squad = json.loads(target_value)
        except (TypeError, ValueError):
            raise DriveExportSelectionError("Phạm vi Khẩu đội không hợp lệ.")
        if not isinstance(target_team, str) or not isinstance(target_squad, str):
            raise DriveExportSelectionError("Phạm vi Khẩu đội không hợp lệ.")
        targets = [
            person for person in unit_people
            if person["trung_doi"].strip().casefold() == target_team.strip().casefold()
            and person["khau_tieu_doi"].strip().casefold() == target_squad.strip().casefold()
        ]
        label = f"Khẩu đội — {target_team} / {target_squad}"
    elif separator and scope_value == "person":
        scope = "person"
        targets = [person for person in unit_people if person["id"] == target_value]
        if not targets:
            raise DriveExportSelectionError("Không tìm thấy cá nhân trong đơn vị hiện tại.")
        label = f"Cá nhân — {targets[0]['ho_ten']}"
    else:
        raise DriveExportSelectionError("Vui lòng chọn phạm vi xuất hợp lệ.")

    if not targets and scope != "unit_root":
        raise DriveExportSelectionError(
            "Phạm vi đã chọn không còn hồ sơ thuộc đơn vị hiện tại."
        )
    return scope, label, targets


def _drive_scope_folder_path(scope, folder_path):
    if scope in {"unit", "unit_root"}:
        return folder_path[:1]
    if scope == "person":
        return folder_path
    if scope == "selected":
        return folder_path[:-1]
    if scope == "cbo":
        return folder_path[:-1]

    group_start = 2 if (
        len(folder_path) > 1
        and folder_path[1] == sanitize_folder_name(DEPARTED_SIBLING_FOLDER)
    ) else 1
    if scope == "team":
        return folder_path[:group_start + 1]
    if scope == "squad":
        return folder_path[:group_start + 2]
    raise ValueError("Phạm vi xuất không hợp lệ.")


def _google_drive_web_view_link(value):
    parsed = urlparse(str(value or ""))
    host = (parsed.hostname or "").casefold()
    return (
        parsed.scheme == "https"
        and (host == "google.com" or host.endswith(".google.com"))
    )


def _get_drive_folder_web_view_link(service, folder_id):
    metadata = service.files().get(
        fileId=folder_id,
        fields="id,name,webViewLink,mimeType,shortcutDetails",
        supportsAllDrives=True,
    ).execute()
    link = metadata.get("webViewLink")
    if not _google_drive_web_view_link(link):
        return None
    return link


def _qr_label_font(size):
    font_candidates = [
        BASE_DIR / "fonts" / "arial.ttf",
        BASE_DIR / "fonts" / "DejaVuSans.ttf",
        Path("/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"),
        Path("/usr/share/fonts/truetype/noto/NotoSans-Regular.ttf"),
        Path(os.environ.get("WINDIR", "C:\\Windows")) / "Fonts" / "arial.ttf",
        Path(os.environ.get("WINDIR", "C:\\Windows")) / "Fonts" / "segoeui.ttf",
    ]
    for font_path in font_candidates:
        if font_path.is_file():
            return ImageFont.truetype(str(font_path), size=size)
    return ImageFont.load_default()


def _make_labeled_qr_png(link, person_name, unit_name):
    qr = qrcode.QRCode(
        error_correction=qrcode.constants.ERROR_CORRECT_M,
        box_size=8,
        border=4,
    )
    qr.add_data(link)
    qr.make(fit=True)
    qr_image = qr.make_image(fill_color="black", back_color="white").convert("RGB")

    label_height = 92
    image = Image.new("RGB", (qr_image.width, qr_image.height + label_height), "white")
    image.paste(qr_image, (0, 0))
    draw = ImageDraw.Draw(image)
    for text, y, start_size in (
        (person_name, qr_image.height + 8, 24),
        (unit_name, qr_image.height + 48, 18),
    ):
        font = _qr_label_font(start_size)
        while draw.textbbox((0, 0), text, font=font)[2] > qr_image.width - 16:
            start_size -= 1
            if start_size < 10:
                break
            font = _qr_label_font(start_size)
        draw.text((8, y), text, fill="black", font=font)

    output = BytesIO()
    image.save(output, format="PNG")
    return output.getvalue()


def _drive_export_payload(
    scope_key, unit_code, enable_public_access, soldier_ids=None
):
    unit_code = _normalize_unit_code(unit_code)
    people = _personnel_records(unit_code)
    scope, scope_label, targets = _resolve_drive_export_scope(
        scope_key, people, unit_code, soldier_ids
    )
    drive_service, folder_cache, cache_generation = _get_cached_drive_resources(
        unit_code
    )
    warnings = []
    records = []
    scope_paths = set()
    assigned_folder_ids = {}
    for assignment in read_assignment_records(unit_code):
        assigned_people = assignment.get("people", [])
        if not isinstance(assigned_people, list):
            continue
        for assigned_person in assigned_people:
            if not isinstance(assigned_person, dict):
                continue
            person_id = str(assigned_person.get("person_id") or "").strip()
            folder_id = str(assigned_person.get("drive_folder_id") or "").strip()
            if person_id and folder_id:
                assigned_folder_ids[person_id] = folder_id
    if scope == "selected":
        selected_ids = list(dict.fromkeys(
            str(person_id).strip()
            for person_id in (soldier_ids or [])
            if str(person_id).strip()
        ))
        matched_ids = {person["id"] for person in targets}
        missing_ids = [person_id for person_id in selected_ids if person_id not in matched_ids]
        if missing_ids:
            missing_labels = ", ".join(f"…{person_id[-6:]}" for person_id in missing_ids)
            warnings.append(
                f"Bỏ qua {len(missing_ids)} lựa chọn không còn thuộc đơn vị này "
                f"(mã hồ sơ: {missing_labels})."
            )
    if not targets:
        warnings.append("Phạm vi đã chọn chưa có hồ sơ cá nhân để xuất.")
    folder_link_cache = {}
    folder_link_errors = {}
    unit_root_path = [sanitize_folder_name(unit_code)]

    for person in targets:
        person_unit = person.get("don_vi") or unit_code
        person_path = []
        lookup_error = None
        try:
            person_path = build_drive_folder_path(
                person_unit,
                person.get("trung_doi"),
                person.get("khau_tieu_doi"),
                person.get("drive_folder_name") or person["ho_ten"],
                departed=person["da_roi_don_vi"],
            )
            scope_path = _drive_scope_folder_path(scope, person_path)
            scope_paths.add(tuple(scope_path))
            try:
                folder_id = find_existing_folder_path(
                    drive_service, person_path, folder_cache=folder_cache
                )
            except (DriveHelperError, HttpError, OSError, ValueError) as error:
                folder_id = None
                lookup_error = error
        except (DriveHelperError, HttpError, OSError, ValueError) as error:
            folder_id = None
            scope_path = []
            lookup_error = error

        link = None
        candidate_folder_ids = list(
            dict.fromkeys(
                folder_id_value
                for folder_id_value in (
                    folder_id,
                    assigned_folder_ids.get(person["id"]),
                )
                if folder_id_value
            )
        )
        folder_link_errors_for_person = []
        for candidate_folder_id in candidate_folder_ids:
            if candidate_folder_id not in folder_link_cache:
                try:
                    folder_link_cache[candidate_folder_id] = _get_drive_folder_web_view_link(
                        drive_service, candidate_folder_id
                    )
                except (DriveHelperError, HttpError, OSError, ValueError) as error:
                    folder_link_cache[candidate_folder_id] = None
                    folder_link_errors[candidate_folder_id] = str(error)
            link = folder_link_cache[candidate_folder_id]
            if link:
                break
            detail = folder_link_errors.get(candidate_folder_id)
            if detail:
                folder_link_errors_for_person.append(detail)

        used_unit_fallback = False
        unit_fallback_folder_found = False
        if (
            not link
            and not candidate_folder_ids
            and lookup_error is None
            and scope == "unit_root"
        ):
            try:
                unit_folder_id = find_existing_folder_path(
                    drive_service, unit_root_path, folder_cache=folder_cache
                )
                if unit_folder_id:
                    unit_fallback_folder_found = True
                    if unit_folder_id not in folder_link_cache:
                        folder_link_cache[unit_folder_id] = (
                            _get_drive_folder_web_view_link(
                                drive_service, unit_folder_id
                            )
                        )
                    link = folder_link_cache[unit_folder_id]
                    used_unit_fallback = bool(link)
            except (DriveHelperError, HttpError, OSError, ValueError) as error:
                folder_link_errors_for_person.append(str(error))

        if used_unit_fallback:
            warnings.append(
                f"Chưa có thư mục riêng cho {person['ho_ten']}; dùng link thư mục cha đơn vị."
            )
        elif not link:
            if folder_link_errors_for_person:
                warnings.append(
                    f"Chưa có link Drive cho {person['ho_ten']}: "
                    f"không lấy được webViewLink ({'; '.join(folder_link_errors_for_person)})."
                )
            elif candidate_folder_ids or unit_fallback_folder_found:
                warnings.append(
                    f"Chưa có link Drive cho {person['ho_ten']}: "
                    "Google Drive không trả về webViewLink hợp lệ."
                )
            elif lookup_error is not None:
                warnings.append(
                    f"Chưa có link Drive cho {person['ho_ten']}: "
                    f"không thể tìm thư mục ({lookup_error})."
                )
            else:
                display_path = "/".join(person_path)
                warnings.append(
                    f"Chưa có link Drive cho {person['ho_ten']}: "
                    f"chưa có thư mục “{display_path}”."
                )

        records.append(
            {
                "unit": str(person.get("don_vi") or unit_code),
                "name": person["ho_ten"],
                "link": link or "",
                "status": "Có link Drive" if link else "Chưa có link Drive",
                "person_id": person["id"],
            }
        )

    if scope in {"unit", "unit_root"}:
        scope_paths.add((sanitize_folder_name(unit_code),))

    if enable_public_access:
        for scope_path in sorted(scope_paths):
            try:
                scope_folder_id = find_existing_folder_path(
                    drive_service, scope_path, folder_cache=folder_cache
                )
                if not scope_folder_id:
                    warnings.append(
                        f"Không thể mở quyền xem: chưa có thư mục phạm vi “{'/'.join(scope_path)}”."
                    )
                elif not ensure_anyone_reader(drive_service, scope_folder_id):
                    warnings.append(
                        f"Không thể mở quyền xem tại phạm vi “{'/'.join(scope_path)}” "
                        "(có thể là shortcut hoặc Drive đang khóa quyền)."
                    )
            except (DriveHelperError, HttpError, OSError, ValueError) as error:
                warnings.append(
                    f"Không thể mở quyền xem tại phạm vi “{'/'.join(scope_path)}”: {error}."
                )

    _save_drive_folder_cache(unit_code, folder_cache, cache_generation)
    return scope, scope_label, records, warnings


def _drive_export_qr_items(records, warnings):
    items = []
    for record in records:
        if record["link"]:
            try:
                qr_bytes = _make_labeled_qr_png(
                    record["link"], record["name"], record["unit"]
                )
            except (OSError, ValueError) as error:
                warnings.append(f"Không tạo được mã QR cho {record['name']}: {error}.")
            else:
                items.append(
                    {
                        **record,
                        "qr_png": qr_bytes,
                        "qr_base64": base64.b64encode(qr_bytes).decode("ascii"),
                    }
                )
    return items


def _drive_export_zip(scope_label, records, warnings):
    output = BytesIO()
    used_names = set()
    with zipfile.ZipFile(output, mode="w", compression=zipfile.ZIP_DEFLATED) as bundle:
        qr_files = []
        for record in records:
            if not record["link"]:
                continue
            try:
                safe_unit = sanitize_folder_name(record["unit"])
                safe_name = sanitize_folder_name(record["name"])
                file_stem = f"{safe_unit}_{safe_name}"
                if file_stem.casefold() in used_names:
                    file_stem = f"{file_stem}_{record['person_id'][-6:]}"
                while file_stem.casefold() in used_names:
                    file_stem += "_"
                qr_png = _make_labeled_qr_png(
                    record["link"], record["name"], record["unit"]
                )
            except (OSError, ValueError) as error:
                warnings.append(f"Không tạo được mã QR cho {record['name']}: {error}.")
                continue
            used_names.add(file_stem.casefold())
            qr_files.append((f"qr_png/{file_stem}.png", qr_png))

        for path, qr_png in qr_files:
            bundle.writestr(path, qr_png)

        text_lines = [f"Phạm vi: {scope_label}", ""]
        for record in records:
            if record["link"]:
                text_lines.append(f"{record['unit']} — {record['name']}: {record['link']}")
            else:
                text_lines.append(
                    f"{record['unit']} — {record['name']}: CHƯA CÓ LINK DRIVE"
                )
        if warnings:
            text_lines.extend(["", "CẢNH BÁO:"])
            text_lines.extend(f"- {warning}" for warning in warnings)
        bundle.writestr("danh_sach_link.txt", "\n".join(text_lines) + "\n")

        csv_output = io.StringIO(newline="")
        writer = csv.writer(csv_output)
        writer.writerow(["Đơn vị", "Họ tên", "Link Google Drive", "Trạng thái"])
        for record in records:
            writer.writerow(
                [record["unit"], record["name"], record["link"], record["status"]]
            )
        bundle.writestr(
            "danh_sach_link.csv",
            csv_output.getvalue().encode("utf-8-sig"),
        )
    output.seek(0)
    return output


def _send_drive_export_zip(unit_code, archive):
    archive = _validate_drive_export_zip(archive)
    filename = f"QR_{unit_code}_zalo.zip"
    response = send_file(
        archive,
        mimetype="application/zip",
        as_attachment=True,
        download_name=filename,
    )
    response.headers["Content-Disposition"] = f'attachment; filename="{filename}"'
    return response


@app.route("/drive-export", methods=["GET", "POST"])
def export_drive_qr():
    params = request.args if request.method == "GET" else request.form
    export_format = params.get(
        "export_format", "zip" if request.method == "GET" else "print"
    )
    if export_format not in {"print", "zip"}:
        return "Định dạng xuất không hợp lệ.", 400
    if request.method == "GET" and params.get("token"):
        job = _load_drive_export_zip_job(params["token"])
        if job is None:
            return (
                "Liên kết tải ZIP không hợp lệ hoặc đã hết hạn.",
                410,
                {"Content-Type": "text/plain; charset=utf-8"},
            )
        unit_code, archive = job
        try:
            return _send_drive_export_zip(unit_code, archive)
        except (
            OSError,
            ValueError,
            TypeError,
            KeyError,
            RuntimeError,
            EOFError,
            zipfile.BadZipFile,
            zipfile.LargeZipFile,
            zlib.error,
        ) as error:
            app.logger.exception("Không thể gửi gói ZIP đã chuẩn bị")
            return (
                f"Không thể gửi gói ZIP: {error}",
                500,
                {"Content-Type": "text/plain; charset=utf-8"},
            )
    account, response = _personnel_action_context()
    if response is not None:
        if export_format == "zip":
            return (
                "Phiên đăng nhập không hợp lệ hoặc đã hết hạn.",
                401,
                {"Content-Type": "text/plain; charset=utf-8"},
            )
        return response
    try:
        unit_code = _session_unit_code(account)
    except ValueError:
        if export_format == "zip":
            return (
                "Phiên đăng nhập không có mã đơn vị hợp lệ.",
                401,
                {"Content-Type": "text/plain; charset=utf-8"},
            )
        raise
    soldier_ids = params.getlist("soldier_ids") or params.getlist(
        "selected_person_ids"
    )
    if not soldier_ids:
        soldier_ids = [
            person_id.strip()
            for ids in params.getlist("ids")
            for person_id in ids.split(",")
            if person_id.strip()
        ]
    scope_key = params.get("scope_key")
    if scope_key is None and soldier_ids:
        scope_key = "selected"
    try:
        scope, scope_label, records, warnings = _drive_export_payload(
            scope_key,
            unit_code,
            request.method == "POST" and params.get("open_view_access") == "1",
            soldier_ids,
        )
    except DriveExportSelectionError as error:
        if export_format == "zip":
            return str(error), 400, {"Content-Type": "text/plain; charset=utf-8"}
        return str(error), 400
    except (DriveHelperError, HttpError, OSError, ValueError) as error:
        app.logger.exception("Không thể chuẩn bị dữ liệu xuất link Google Drive")
        if export_format == "zip":
            return (
                f"Không thể xuất dữ liệu Google Drive: {error}",
                500,
                {"Content-Type": "text/plain; charset=utf-8"},
            )
        return (
            render_template_string(
                DRIVE_QR_PRINT_PAGE,
                scope_label="Không thể xuất",
                items=[],
                warnings=[f"Không thể kết nối hoặc đọc Google Drive: {error}"],
            ),
            502,
        )

    if export_format == "zip":
        if not records:
            return (
                "Không có hồ sơ để tạo gói ZIP.",
                400,
                {"Content-Type": "text/plain; charset=utf-8"},
            )
        try:
            archive = _drive_export_zip(scope_label, records, warnings)
            archive = _validate_drive_export_zip(archive)
            if request.method == "POST":
                token = _store_drive_export_zip_job(unit_code, archive)
                return redirect(
                    url_for("export_drive_qr", token=token),
                    code=303,
                )
            return _send_drive_export_zip(unit_code, archive)
        except (
            OSError,
            ValueError,
            TypeError,
            KeyError,
            RuntimeError,
            EOFError,
            zipfile.BadZipFile,
            zipfile.LargeZipFile,
            zlib.error,
        ) as error:
            app.logger.exception("Không thể tạo hoặc xác minh gói ZIP gửi Zalo")
            return (
                f"Không thể tạo gói ZIP gửi Zalo: {error}",
                500,
                {"Content-Type": "text/plain; charset=utf-8"},
            )

    items = _drive_export_qr_items(records, warnings)
    return render_template_string(
        DRIVE_QR_PRINT_PAGE,
        scope=scope,
        scope_label=scope_label,
        items=items,
        warnings=warnings,
    )


def _drive_error_status(error):
    current_error = error
    seen = set()
    while current_error is not None and id(current_error) not in seen:
        seen.add(id(current_error))
        response = getattr(current_error, "resp", None)
        status = getattr(response, "status", None)
        if status is None:
            status = getattr(current_error, "status_code", None)
        if status is not None:
            try:
                return int(status)
            except (TypeError, ValueError):
                pass
        current_error = (
            getattr(current_error, "__cause__", None)
            or getattr(current_error, "__context__", None)
        )
    return None


def _should_invalidate_drive_cache(error):
    if _drive_error_status(error) in {401, 403, 404}:
        return True
    return isinstance(error, DriveHelperError) and "auth" in str(error).casefold()


def _upload_drive_media_with_retry(
    destination, person, unit_code, drive_service, folder_cache, generation
):
    try:
        result = upload_file_to_drive(
            destination,
            person.get("don_vi") or unit_code,
            person.get("trung_doi"),
            person.get("khau_tieu_doi"),
            person.get("drive_folder_name") or person.get("name"),
            service=drive_service,
            folder_cache=folder_cache,
        )
        return result, drive_service, folder_cache, generation
    except (DriveHelperError, HttpError, OSError, ValueError) as error:
        if not _should_invalidate_drive_cache(error):
            raise
        _invalidate_drive_cache(unit_code)
        drive_service, folder_cache, generation = _get_cached_drive_resources(
            unit_code
        )
        result = upload_file_to_drive(
            destination,
            person.get("don_vi") or unit_code,
            person.get("trung_doi"),
            person.get("khau_tieu_doi"),
            person.get("drive_folder_name") or person.get("name"),
            service=drive_service,
            folder_cache=folder_cache,
        )
        return result, drive_service, folder_cache, generation


def _copy_drive_media(source_file_id, folder_path, drive_service, folder_cache):
    folder_id, safe_path = find_or_create_folder_path(
        drive_service, folder_path, folder_cache=folder_cache
    )
    copied = drive_service.files().copy(
        fileId=source_file_id,
        body={"parents": [folder_id]},
        fields="id, webViewLink",
        supportsAllDrives=True,
    ).execute()
    file_id = copied.get("id")
    if not file_id:
        raise DriveHelperError("Google Drive không trả về mã file đã sao chép.")
    web_view_link = copied.get("webViewLink")
    if not web_view_link:
        copied = drive_service.files().get(
            fileId=file_id,
            fields="id, webViewLink",
            supportsAllDrives=True,
        ).execute()
        web_view_link = copied.get("webViewLink")
    if not web_view_link:
        raise DriveHelperError("Google Drive không trả về liên kết xem file.")
    return {
        "file_id": file_id,
        "webViewLink": web_view_link,
        "folder_id": folder_id,
        "folder_path": "/".join(safe_path),
    }


@app.post("/personnel/import")
def import_personnel():
    account, response = _personnel_action_context()
    if response is not None:
        return response
    unit_code = _session_unit_code(account)
    uploaded_file = request.files.get("excel_file")
    if uploaded_file is None or not uploaded_file.filename:
        flash("Vui lòng chọn file Excel .xlsx.", "error")
        return redirect(url_for("index"))
    if Path(uploaded_file.filename).suffix.lower() != ".xlsx":
        flash("Chỉ chấp nhận file Excel có đuôi .xlsx.", "error")
        return redirect(url_for("index"))

    try:
        with tempfile.TemporaryDirectory() as temporary_directory:
            workbook_path = Path(temporary_directory) / "personnel.xlsx"
            uploaded_file.save(workbook_path)
            imported, _ = parse_excel_personnel(
                workbook_path,
                default_unit=unit_code,
                unassigned_folder="cbộ",
            )
        if not imported:
            flash("File Excel không có hồ sơ hợp lệ để nạp.", "error")
            return redirect(url_for("index"))
    except (OSError, ValueError, InvalidFileException, zipfile.BadZipFile) as error:
        app.logger.exception("Không thể nạp hồ sơ từ file Excel")
        flash(f"Không thể đọc file Excel: {error}", "error")
        return redirect(url_for("index"))

    transitions = []
    new_person_ids = set()
    with PERSONNEL_LOCK:
        people = load_personnel(
            include_departed=True, unit_code=unit_code
        )
        default_unit = unit_code
        for imported_person in imported:
            imported_person["don_vi"] = unit_code
        for index, person in enumerate(people):
            if not person.get("don_vi"):
                person["don_vi"] = default_unit
                people[index] = _normalize_personnel_record(person)
        unmatched_by_key = defaultdict(deque)
        unmatched_by_name_unit = defaultdict(list)
        unmatched_indices = set(range(len(people)))
        for index, person in enumerate(people):
            match_key = build_person_match_key(person)
            unmatched_by_key[match_key].append(index)
            unmatched_by_name_unit[match_key[:2]].append(index)

        updated_count = 0
        for imported_person in imported:
            key = build_person_match_key(imported_person)
            candidates = unmatched_by_key.get(key)
            while candidates and candidates[0] not in unmatched_indices:
                candidates.popleft()
            index = candidates.popleft() if candidates else None
            if index is None:
                name_unit_key = build_person_match_key(imported_person)[:2]
                fallback_candidates = [
                    candidate
                    for candidate in unmatched_by_name_unit.get(name_unit_key, [])
                    if candidate in unmatched_indices
                    and (
                        len(key) == 2
                        or len(build_person_match_key(people[candidate])) == 2
                    )
                ]
                if len(fallback_candidates) == 1:
                    index = fallback_candidates[0]
            if index is not None:
                unmatched_indices.remove(index)
                previous = people[index]
                updated = dict(previous)
                for field, value in imported_person.items():
                    if field in {
                        "id",
                        "name",
                        "tieu_doi",
                        "trang_thai",
                        "da_roi_don_vi",
                        "is_duplicate_name",
                        "display_label",
                        "drive_folder_name",
                    }:
                        continue
                    if value not in ("", None):
                        updated[field] = value
                updated["id"] = previous["id"]
                updated["trang_thai"] = previous["trang_thai"]
                updated["drive_folder_name"] = previous["drive_folder_name"]
                updated = _normalize_personnel_record(updated)
                if (
                    previous.get("trung_doi") != updated.get("trung_doi")
                    or previous.get("khau_tieu_doi")
                    != updated.get("khau_tieu_doi")
                ):
                    transitions.append((dict(previous), dict(updated)))
                people[index] = updated
                updated_count += 1
            else:
                new_person = dict(imported_person)
                new_person["id"] = uuid.uuid4().hex
                new_person = _normalize_personnel_record(new_person)
                people.append(new_person)
                new_person_ids.add(new_person["id"])

        duplicate_unit_names = {}
        for person in people:
            key = (
                person.get("don_vi", "").casefold(),
                person["ho_ten"].casefold(),
            )
            duplicate_unit_names[key] = duplicate_unit_names.get(key, 0) + 1
        for person in people:
            key = (
                person.get("don_vi", "").casefold(),
                person["ho_ten"].casefold(),
            )
            if person["id"] in new_person_ids and duplicate_unit_names[key] > 1:
                person["drive_folder_name"] = _unique_drive_folder_name(person)
        write_personnel_records(people, unit_code)

    moved_count, move_failures = _move_members_to_new_groups(account, transitions)
    if move_failures:
        flash(
            f"Đã hợp nhất Excel ({updated_count} cập nhật, "
            f"{len(new_person_ids)} thêm mới), nhưng có lỗi dời thư mục Drive: "
            + "; ".join(move_failures),
            "error",
        )
    else:
        flash(
            f"Đã hợp nhất Excel: {updated_count} hồ sơ cập nhật, "
            f"{len(new_person_ids)} hồ sơ mới, giữ lại hồ sơ không có trong file; "
            f"đã dời {moved_count} thư mục Drive.",
            "success",
        )
    return redirect(url_for("index"))


@app.post("/personnel/save")
def save_personnel():
    account, response = _personnel_action_context()
    if response is not None:
        return response
    unit_code = _session_unit_code(account)
    person_id = request.form.get("id", "").strip()
    name = request.form.get("ho_ten", "").strip()
    status = request.form.get("trang_thai", "").strip()
    overwrite_duplicate = request.form.get("overwrite_duplicate") == "1"
    allow_duplicate = request.form.get("allow_duplicate") == "1"
    if not name:
        flash("Họ và tên là bắt buộc.", "error")
        return redirect(url_for("index"))
    if status not in ALL_STATUSES:
        flash("Trạng thái hồ sơ không hợp lệ.", "error")
        return redirect(url_for("index"))
    try:
        departure_date = _form_date(request.form.get("ngay_roi_don_vi"))
    except ValueError as error:
        flash(str(error), "error")
        return redirect(url_for("index"))

    depart_transitions = []
    group_transitions = []
    overwritten_existing = False
    with PERSONNEL_LOCK:
        people = load_personnel(
            include_departed=True, unit_code=unit_code
        )
        existing = next((person for person in people if person["id"] == person_id), None)
        if person_id and existing is None:
            flash("Không tìm thấy hồ sơ cần chỉnh sửa.", "error")
            return redirect(url_for("index"))

        if existing is None:
            same_name_people = [
                person
                for person in people
                if person["ho_ten"].casefold() == name.casefold()
            ]
            if same_name_people and overwrite_duplicate:
                active_matches = [
                    person for person in same_name_people if not person["da_roi_don_vi"]
                ]
                existing = active_matches[0] if active_matches else same_name_people[0]
                person_id = existing["id"]
                overwritten_existing = True
            elif same_name_people and not allow_duplicate:
                flash(
                    f"Đã có hồ sơ trùng tên “{name}” trong đơn vị {unit_code}. "
                    "Hãy tick “ghi đè vào hồ sơ cũ” để cập nhật đúng người, hoặc tick “Cho phép tạo hồ sơ mới” nếu là 2 người khác nhau.",
                    "error",
                )
                return redirect(url_for("index"))

        previous_snapshot = dict(existing) if existing else None
        updated = dict(existing or {})
        for field in PERSONNEL_FIELDS:
            if field == "ngay_roi_don_vi":
                updated[field] = departure_date
            elif field == "trang_thai":
                updated[field] = status
            else:
                updated[field] = request.form.get(field, "").strip()
        updated["id"] = person_id or uuid.uuid4().hex
        updated = _normalize_personnel_record(updated)
        updated["don_vi"] = unit_code
        if existing:
            updated["drive_folder_name"] = existing["drive_folder_name"]
        elif any(
            person["ho_ten"].casefold() == updated["ho_ten"].casefold()
            for person in people
        ):
            updated["drive_folder_name"] = _unique_drive_folder_name(updated)

        if existing:
            if (
                status in DEPARTED_STATUSES
                and existing["trang_thai"] not in DEPARTED_STATUSES
            ):
                depart_transitions.append(dict(existing))
            elif (
                previous_snapshot.get("trung_doi") != updated.get("trung_doi")
                or previous_snapshot.get("khau_tieu_doi") != updated.get("khau_tieu_doi")
            ):
                group_transitions.append((previous_snapshot, dict(updated)))
            people = [
                updated if person["id"] == existing["id"] else person for person in people
            ]
        else:
            people.append(updated)
        write_personnel_records(people, unit_code)

    if depart_transitions:
        failures = _move_members_to_departed(account, depart_transitions)
        if failures:
            flash(
                "Đã cập nhật hồ sơ nhưng chưa chuyển được thư mục Drive: "
                + "; ".join(failures),
                "error",
            )
        else:
            flash(
                "Đã cập nhật trạng thái và chuyển thư mục sang Đã rời khỏi đơn vị.",
                "success",
            )
    elif group_transitions:
        moved_count, move_failures = _move_members_to_new_groups(
            account, group_transitions
        )
        if move_failures:
            flash(
                "Đã cập nhật hồ sơ nhưng có lỗi dời thư mục Drive: "
                + "; ".join(move_failures),
                "error",
            )
        else:
            flash(
                f"Đã cập nhật hồ sơ và dời {moved_count} thư mục Drive sang nhóm mới.",
                "success",
            )
    elif overwritten_existing:
        flash("Đã ghi đè vào hồ sơ cũ (giữ nguyên mã và media Drive).", "success")
    else:
        flash("Đã lưu hồ sơ.", "success")
    return redirect(url_for("index"))


@app.post("/personnel/delete")
def delete_personnel():
    account, response = _personnel_action_context()
    if response is not None:
        return response
    unit_code = _session_unit_code(account)
    person_id = request.form.get("person_id", "").strip()
    if not person_id:
        flash("Thiếu mã hồ sơ cần xóa.", "error")
        return redirect(url_for("index"))

    with PERSONNEL_LOCK:
        people = load_personnel(include_departed=True, unit_code=unit_code)
        remaining = [person for person in people if person["id"] != person_id]
        if len(remaining) == len(people):
            flash("Không tìm thấy hồ sơ cần xóa.", "error")
            return redirect(url_for("index"))
        write_personnel_records(remaining, unit_code)

    flash("Đã xóa hồ sơ khỏi danh sách (không xóa file trên Drive).", "success")
    return redirect(url_for("index"))


@app.post("/personnel/bulk-edit")
def bulk_edit_personnel():
    account, response = _personnel_action_context()
    if response is not None:
        return response
    unit_code = _session_unit_code(account)
    selected_ids = set(request.form.getlist("person_ids"))
    fields = (
        "trang_thai",
        "ngay_roi_don_vi",
        "ghi_chu",
        "trung_doi",
        "khau_tieu_doi",
    )
    updates = {
        field: request.form.get(field, "").strip()
        for field in fields
        if request.form.get(f"apply_{field}") == "on"
    }
    if not selected_ids:
        flash("Hãy tích chọn ít nhất một hồ sơ.", "error")
        return redirect(url_for("index"))
    if not updates:
        flash("Hãy chọn ít nhất một trường cần sửa.", "error")
        return redirect(url_for("index"))
    if "trang_thai" in updates and updates["trang_thai"] not in ALL_STATUSES:
        flash("Trạng thái hồ sơ không hợp lệ.", "error")
        return redirect(url_for("index"))
    if "ngay_roi_don_vi" in updates:
        try:
            updates["ngay_roi_don_vi"] = _form_date(updates["ngay_roi_don_vi"])
        except ValueError as error:
            flash(str(error), "error")
            return redirect(url_for("index"))

    depart_transitions = []
    group_transitions = []
    with PERSONNEL_LOCK:
        people = load_personnel(
            include_departed=True, unit_code=unit_code
        )
        matched_ids = {
            person["id"] for person in people if person["id"] in selected_ids
        }
        if matched_ids != selected_ids:
            flash("Danh sách hồ sơ được chọn không hợp lệ.", "error")
            return redirect(url_for("index"))
        for index, person in enumerate(people):
            if person["id"] not in selected_ids:
                continue
            previous = dict(person)
            person.update(updates)
            normalized = _normalize_personnel_record(person)
            if "trang_thai" in updates and updates["trang_thai"] in DEPARTED_STATUSES:
                if previous["trang_thai"] not in DEPARTED_STATUSES:
                    depart_transitions.append(previous)
            elif (
                previous.get("trung_doi") != normalized.get("trung_doi")
                or previous.get("khau_tieu_doi") != normalized.get("khau_tieu_doi")
            ):
                group_transitions.append((previous, dict(normalized)))
            people[index] = normalized
        write_personnel_records(people, unit_code)

    depart_failures = (
        _move_members_to_departed(account, depart_transitions)
        if depart_transitions
        else []
    )
    moved_count, group_failures = (
        _move_members_to_new_groups(account, group_transitions)
        if group_transitions
        else (0, [])
    )
    failures = depart_failures + group_failures
    if failures:
        flash(
            f"Đã sửa {len(selected_ids)} hồ sơ nhưng có lỗi chuyển thư mục Drive: "
            + "; ".join(failures),
            "error",
        )
    elif depart_transitions or moved_count:
        flash(
            f"Đã sửa {len(selected_ids)} hồ sơ, chuyển {len(depart_transitions)} hồ sơ rời đơn vị "
            f"và dời {moved_count} thư mục Drive.",
            "success",
        )
    else:
        flash(f"Đã sửa {len(selected_ids)} hồ sơ.", "success")
    return redirect(url_for("index"))


@app.route("/login", methods=["GET", "POST"])
def login():
    if signed_in_account() is not None:
        return redirect(url_for("index"))
    error = None
    if request.method == "POST":
        username = request.form.get("username", "").strip().lower()
        password = request.form.get("password", "")
        account = load_accounts().get(username)
        password_matches, upgrade_password = (
            _password_matches(account, password) if account else (False, False)
        )
        if account and password_matches:
            if upgrade_password:
                account["password_hash"] = generate_password_hash(password)
                account.pop("password", None)
                save_account(username, account)
            session.clear()
            session["username"] = username
            unit_code = _stored_unit_code(account.get("unit_code"))
            if unit_code:
                session["unit_code"] = unit_code
            return redirect(url_for("index"))
        error = "Tài khoản hoặc mật khẩu không đúng."
    return render_auth_page("login", "Đăng nhập", error=error)


@app.route("/register", methods=["GET", "POST"])
def register():
    if signed_in_account() is not None:
        return redirect(url_for("index"))
    error = None
    if request.method == "POST":
        username = request.form.get("username", "").strip().lower()
        password = request.form.get("password", "")
        confirm_password = request.form.get("confirm_password", "")
        if not USERNAME_PATTERN.fullmatch(username):
            error = "Tài khoản cần có 3–32 ký tự chữ, số hoặc dấu gạch dưới."
        elif len(password) < 6:
            error = "Mật khẩu cần có ít nhất 6 ký tự."
        elif password != confirm_password:
            error = "Mật khẩu nhập lại không khớp."
        else:
            with ACCOUNT_LOCK:
                accounts = load_accounts()
                if username in accounts:
                    error = "Tài khoản này đã tồn tại."
                else:
                    accounts[username] = {
                        "password_hash": generate_password_hash(password),
                        "unit": {"c": "", "d": "", "e": "", "f": ""},
                        "unit_code": "",
                        "drive_folder_name": "",
                        "drive_root_id": "",
                        "setup_step": "unit",
                    }
                    write_accounts(accounts)
                    session.clear()
                    session["username"] = username
                    return redirect(url_for("index"))
    return render_auth_page("register", "Tạo tài khoản mới", error=error)


@app.route("/unit", methods=["GET", "POST"])
def unit_setup():
    account = signed_in_account()
    if account is None:
        return redirect(url_for("login"))
    step = account.get("setup_step")
    if step == "done":
        return redirect(url_for("index"))
    if step == "drive":
        return redirect(url_for("drive_setup"))
    if step != "unit":
        abort(500, description="Tài khoản có setup_step không hợp lệ.")

    raw_unit_code = str(account.get("unit_code") or "")
    if request.method == "POST":
        raw_unit_code = request.form.get("unit_code", "")
        try:
            unit_code = _normalize_unit_code(raw_unit_code)
        except ValueError as error:
            return render_auth_page(
                "unit", "Khai báo đơn vị", error=str(error), unit_code=raw_unit_code
            )
        with ACCOUNT_LOCK:
            if _unit_code_in_use(unit_code, session["username"]):
                error = "Mã đơn vị đã tồn tại, vui lòng đăng nhập hoặc chọn mã khác."
            else:
                account["unit"] = _unit_code_components(unit_code)
                account["unit_code"] = unit_code
                account["setup_step"] = "drive"
                save_account(session["username"], account)
                session["unit_code"] = unit_code
                return redirect(url_for("drive_setup"))
        return render_auth_page(
            "unit", "Khai báo đơn vị", error=error, unit_code=raw_unit_code
        )
    return render_auth_page("unit", "Khai báo đơn vị", unit_code=raw_unit_code)


@app.route("/drive", methods=["GET", "POST"])
def drive_setup():
    account = signed_in_account()
    if account is None:
        return redirect(url_for("login"))
    step = account.get("setup_step")
    if step == "unit":
        return redirect(url_for("unit_setup"))
    if step == "done":
        return redirect(url_for("index"))
    if step != "drive":
        abort(500, description="Tài khoản có setup_step không hợp lệ.")

    unit_code = _stored_unit_code(account.get("unit_code")) or "c16e6"
    folder_name = account.get("drive_folder_name") or unit_code
    drive_root_id = str(account.get("drive_root_id") or "")
    if request.method == "POST":
        folder_name = request.form.get("folder_name", "").strip()
        drive_root_id = request.form.get("drive_root_id", "").strip()
        if not folder_name:
            return render_auth_page(
                "drive", "Kết nối Google Drive",
                error="Vui lòng nhập tên thư mục cha.", unit_code=unit_code,
                folder_name=folder_name, drive_root_id=drive_root_id,
            )
        if _drive_root_in_use(drive_root_id, unit_code, session["username"]):
            return render_auth_page(
                "drive", "Kết nối Google Drive",
                error="ID thư mục Drive này đang được gắn cho đơn vị khác.",
                unit_code=unit_code, folder_name=folder_name,
                drive_root_id=drive_root_id,
            )
        account["drive_folder_name"] = folder_name
        account["drive_root_id"] = drive_root_id
        account["setup_step"] = "done"
        save_account(session["username"], account)
        session["unit_code"] = unit_code
        return redirect(url_for("index"))
    return render_auth_page(
        "drive", "Kết nối Google Drive", unit_code=unit_code,
        folder_name=folder_name, drive_root_id=drive_root_id,
    )


@app.route("/options", methods=["GET", "POST"])
def options():
    account = signed_in_account()
    if account is None:
        return redirect(url_for("login"))
    step = account.get("setup_step")
    if step == "unit":
        return redirect(url_for("unit_setup"))
    if step == "drive":
        return redirect(url_for("drive_setup"))
    if step != "done":
        abort(500, description="Tài khoản có setup_step không hợp lệ.")

    saved_unit_code = _stored_unit_code(account.get("unit_code")) or "c16e6"
    saved_folder_name = account.get("drive_folder_name") or saved_unit_code
    folder_name = saved_folder_name
    drive_root_id = str(account.get("drive_root_id") or "")
    raw_unit_code = saved_unit_code
    error = None
    success = None

    if request.method == "POST":
        raw_unit_code = request.form.get("unit_code", "")
        folder_name = request.form.get("folder_name", "").strip()
        drive_root_id = request.form.get("drive_root_id", "").strip()
        try:
            unit_code = _normalize_unit_code(raw_unit_code)
        except ValueError as exception:
            error = str(exception)
        else:
            with ACCOUNT_LOCK:
                if not folder_name:
                    error = "Vui lòng nhập tên thư mục cha trên Google Drive."
                elif (
                    unit_code != saved_unit_code
                    and _unit_code_in_use(unit_code, session["username"])
                ):
                    error = "Mã đơn vị đã tồn tại, vui lòng đăng nhập hoặc chọn mã khác."
                elif _drive_root_in_use(
                    drive_root_id, unit_code, session["username"]
                ):
                    error = "ID thư mục Drive này đang được gắn cho đơn vị khác."
                else:
                    account["unit"] = _unit_code_components(unit_code)
                    account["unit_code"] = unit_code
                    account["drive_folder_name"] = folder_name
                    account["drive_root_id"] = drive_root_id
                    save_account(session["username"], account)
                    saved_unit_code = unit_code
                    saved_folder_name = folder_name
                    session["unit_code"] = unit_code
                    success = "Đã lưu thông tin đơn vị và cập nhật kết nối Drive giả lập."

    return render_auth_page(
        "options",
        "Tùy chọn (Option)",
        error=error,
        success=success,
        unit_code=raw_unit_code if request.method == "POST" else saved_unit_code,
        current_unit_code=saved_unit_code,
        folder_name=folder_name,
        current_folder_name=saved_folder_name,
        drive_root_id=drive_root_id,
    )


@app.get("/drive/connect")
def drive_connect():
    account = signed_in_account()
    if account is None:
        return redirect(url_for("login"))
    unit_code = _stored_unit_code(account.get("unit_code")) or _stored_unit_code(
        session.get("unit_code")
    )
    if not unit_code:
        return "Vui lòng khai báo mã đơn vị trước khi liên kết Google Drive.", 400

    client_id = os.environ.get("GOOGLE_OAUTH_CLIENT_ID", "").strip()
    redirect_uri = os.environ.get("GOOGLE_OAUTH_REDIRECT_URI", "").strip()
    if not client_id or not redirect_uri:
        return "Thiếu GOOGLE_OAUTH_CLIENT_ID hoặc GOOGLE_OAUTH_REDIRECT_URI.", 500

    state = secrets.token_urlsafe(16)
    session["oauth_state"] = state
    session["oauth_unit_code"] = unit_code

    params = {
        "client_id": client_id,
        "redirect_uri": redirect_uri,
        "response_type": "code",
        "scope": GOOGLE_DRIVE_SCOPE,
        "access_type": "offline",
        "prompt": "consent",
        "state": state,
    }
    return redirect("https://accounts.google.com/o/oauth2/v2/auth?" + urlencode(params))


@app.get("/oauth/callback")
def oauth_callback():
    if request.args.get("state") != session.get("oauth_state"):
        return "State OAuth không hợp lệ.", 400

    unit_code = _stored_unit_code(session.get("oauth_unit_code"))
    code = request.args.get("code")
    if not unit_code or not code:
        return "Thiếu mã xác thực hoặc mã đơn vị.", 400

    client_id = os.environ.get("GOOGLE_OAUTH_CLIENT_ID", "").strip()
    client_secret = os.environ.get("GOOGLE_OAUTH_CLIENT_SECRET", "").strip()
    redirect_uri = os.environ.get("GOOGLE_OAUTH_REDIRECT_URI", "").strip()
    if not client_id or not client_secret or not redirect_uri:
        return "Thiếu cấu hình Google OAuth trên máy chủ.", 500

    resp = requests.post(
        "https://oauth2.googleapis.com/token",
        data={
            "code": code,
            "client_id": client_id,
            "client_secret": client_secret,
            "redirect_uri": redirect_uri,
            "grant_type": "authorization_code",
        },
        timeout=20,
    )
    token_data = resp.json() if resp.ok else {}
    refresh_token = token_data.get("refresh_token")
    if not refresh_token:
        return (
            "Google không trả về refresh_token. Hãy gỡ quyền ứng dụng ở tài khoản Google rồi thử lại.",
            400,
        )

    save_unit_refresh_token(unit_code=unit_code, refresh_token=refresh_token)
    _invalidate_drive_cache(unit_code)
    flash(f"Đã liên kết Google Drive cho đơn vị {unit_code}.", "success")
    return redirect(url_for("options"))


@app.post("/logout")
def logout():
    session.clear()
    return redirect(url_for("login"))


@app.get("/media/<path:filename>")
def media_file(filename):
    account = signed_in_account()
    if account is None or account.get("setup_step") != "done":
        return redirect(url_for("index"))
    _, _, media_dir = _unit_storage_paths(_session_unit_code(account))
    _ensure_legacy_unit_data_split()
    return send_from_directory(media_dir, filename)


@app.post("/assign")
def assign_media():
    account = signed_in_account()
    if account is None:
        return jsonify(error="Vui lòng đăng nhập."), 401
    if account.get("setup_step") != "done":
        return jsonify(error="Vui lòng hoàn tất thiết lập tài khoản trước."), 403
    unit_code = _session_unit_code(account)

    uploaded_file = request.files.get("media")
    if uploaded_file is None or not uploaded_file.filename:
        return jsonify(error="Vui lòng chụp ảnh hoặc quay video trước."), 400

    person_ids = list(dict.fromkeys(request.form.getlist("people")))
    if not person_ids:
        return jsonify(error="Vui lòng chọn ít nhất một đồng chí."), 400
    personnel = load_personnel(unit_code=unit_code)
    personnel_by_id = {person["id"]: person for person in personnel}
    if any(person_id not in personnel_by_id for person_id in person_ids):
        return jsonify(error="Danh sách người được chọn không hợp lệ."), 400
    selected_people = [personnel_by_id[person_id] for person_id in person_ids]

    safe_original_name = secure_filename(uploaded_file.filename)
    extension = Path(safe_original_name).suffix.lower()
    media_type = (uploaded_file.mimetype or "").lower()
    if not media_type.startswith(("image/", "video/")):
        media_type = (mimetypes.guess_type(safe_original_name)[0] or media_type).lower()
    if not extension or extension not in ALLOWED_EXTENSIONS or not media_type.startswith(("image/", "video/")):
        return jsonify(error="Chỉ chấp nhận tệp ảnh hoặc video từ camera."), 400

    _, _, media_dir = _unit_storage_paths(unit_code)
    _ensure_legacy_unit_data_split()
    media_dir.mkdir(parents=True, exist_ok=True)
    filename = f"{uuid.uuid4().hex}{extension}"
    destination = media_dir / filename
    assignment_id = uuid.uuid4().hex
    person_records = []
    folder_groups = {}
    for person in selected_people:
        person_unit_code = str(person.get("don_vi") or unit_code).lower()
        member_folder_name = person.get("drive_folder_name") or person.get("name")
        folder_path = build_drive_folder_path(
            person_unit_code,
            person.get("trung_doi"),
            person.get("khau_tieu_doi"),
            member_folder_name,
        )
        person_record = {
            "person_id": person["id"],
            "name": person["name"],
            "unit_code": person_unit_code,
            "trung_doi": folder_path[1],
            "khau_tieu_doi": person.get("khau_tieu_doi", ""),
            "drive_folder_path": folder_path,
            "drive_file_id": None,
            "drive_link": None,
            "drive_status": "pending",
        }
        person_records.append(person_record)
        folder_groups.setdefault(tuple(folder_path), []).append((person, person_record))

    try:
        uploaded_file.save(destination)
        with FILE_LOCK:
            records = read_assignment_records(unit_code)
            records.append({
                "assignment_id": assignment_id,
                "unit_code": unit_code,
                "filename": filename,
                "people": person_records,
                "drive_status": "pending",
                "created_at": datetime.now(timezone.utc).isoformat(),
            })
            write_assignment_records(records, unit_code)
    except (OSError, ValueError, json.JSONDecodeError):
        app.logger.exception("Không thể lưu media hoặc cập nhật gan_media_test.json")
        if destination.exists():
            destination.unlink()
        return jsonify(error="Không thể lưu tệp hoặc cập nhật danh sách gán."), 500

    drive_service = None
    folder_cache = {}
    cache_generation = None
    service_error = None
    try:
        drive_service, folder_cache, cache_generation = (
            _get_cached_drive_resources(unit_code)
        )
    except DriveHelperError as error:
        service_error = str(error)
        app.logger.error("Không thể kết nối Google Drive: %s", error)

    copy_source = None
    for folder_path, group in folder_groups.items():
        person = group[0][0]
        result = None
        upload_error = service_error
        if drive_service is not None:
            if copy_source is not None:
                try:
                    result = _copy_drive_media(
                        copy_source["file_id"],
                        folder_path,
                        drive_service,
                        folder_cache,
                    )
                    upload_error = None
                except (
                    DriveHelperError,
                    HttpError,
                    OSError,
                    ValueError,
                ) as error:
                    app.logger.warning(
                        "Không thể sao chép media trên Google Drive; sẽ tải lên: %s",
                        error,
                    )
                    if _should_invalidate_drive_cache(error):
                        _invalidate_drive_cache(unit_code)
                        try:
                            drive_service, folder_cache, cache_generation = (
                                _get_cached_drive_resources(unit_code)
                            )
                        except DriveHelperError as refresh_error:
                            drive_service = None
                            upload_error = str(refresh_error)
                    if drive_service is not None:
                        try:
                            (
                                result,
                                drive_service,
                                folder_cache,
                                cache_generation,
                            ) = _upload_drive_media_with_retry(
                                destination,
                                person,
                                unit_code,
                                drive_service,
                                folder_cache,
                                cache_generation,
                            )
                            copy_source = result
                            upload_error = None
                        except (
                            DriveHelperError,
                            HttpError,
                            OSError,
                            ValueError,
                        ) as upload_exception:
                            upload_error = str(upload_exception)
                            app.logger.error(
                                "Không thể tải media lên Google Drive: %s",
                                upload_exception,
                            )
            else:
                try:
                    (
                        result,
                        drive_service,
                        folder_cache,
                        cache_generation,
                    ) = _upload_drive_media_with_retry(
                        destination,
                        person,
                        unit_code,
                        drive_service,
                        folder_cache,
                        cache_generation,
                    )
                    copy_source = result
                    upload_error = None
                except (
                    DriveHelperError,
                    HttpError,
                    OSError,
                    ValueError,
                ) as error:
                    upload_error = str(error)
                    app.logger.error(
                        "Không thể tải media lên Google Drive: %s", error
                    )

        for _, person_record in group:
            if result is None:
                person_record["drive_status"] = "error"
                person_record["drive_error"] = (
                    upload_error or "Không thể kết nối Google Drive."
                )
            else:
                person_record["drive_file_id"] = result["file_id"]
                person_record["drive_link"] = result["webViewLink"]
                person_record["drive_folder_id"] = result["folder_id"]
                person_record["drive_folder_path"] = result["folder_path"].split("/")
                person_record["drive_status"] = "uploaded"

    if cache_generation is not None:
        _save_drive_folder_cache(unit_code, folder_cache, cache_generation)

    try:
        update_assignment_record(assignment_id, person_records, unit_code)
    except (OSError, ValueError, json.JSONDecodeError):
        app.logger.exception("Media đã lưu cục bộ nhưng không thể cập nhật kết quả Drive")
        return jsonify(
            error="Media đã lưu cục bộ nhưng không thể cập nhật kết quả Drive trong JSON.",
            filename=filename,
            saved_locally=True,
        ), 500

    drive_errors = [
        {"name": person["name"], "error": person["drive_error"]}
        for person in person_records
        if person["drive_status"] == "error"
    ]
    drive_uploaded = sum(
        person["drive_status"] == "uploaded" for person in person_records
    )
    return jsonify(
        filename=filename,
        people=[person["name"] for person in person_records],
        saved_locally=True,
        drive_uploaded=drive_uploaded,
        drive_total=len(person_records),
        drive_errors=drive_errors,
    ), 201


if __name__ == "__main__":
    app.run(host="0.0.0.0", port=5000)