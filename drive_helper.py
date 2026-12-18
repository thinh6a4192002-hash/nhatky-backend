import logging
import mimetypes
import os
import re
import unicodedata
import uuid
from pathlib import Path

import httplib2
from google.auth.exceptions import GoogleAuthError
from google.auth.transport.requests import Request
from google.oauth2.credentials import Credentials
from google_auth_oauthlib.flow import InstalledAppFlow
from googleapiclient.discovery import build
from googleapiclient.errors import HttpError
from googleapiclient.http import MediaIoBaseUpload
from oauthlib.oauth2 import OAuth2Error
from requests.exceptions import RequestException


BASE_DIR = Path(__file__).resolve().parent
CREDENTIALS_FILE = BASE_DIR / "credentials.json"
CREDENTIALS_FALLBACK_FILE = BASE_DIR / "credentials.json.json"
TOKEN_FILE = BASE_DIR / "token.json"
DRIVE_SCOPES = ["https://www.googleapis.com/auth/drive"]
FOLDER_MIME_TYPE = "application/vnd.google-apps.folder"
DEPARTED_SIBLING_FOLDER = "Đã rời khỏi đơn vị"
logger = logging.getLogger(__name__)


class DriveHelperError(RuntimeError):
    """Raised when Google Drive authentication or an API operation fails."""


def sanitize_folder_name(name):
    normalized = unicodedata.normalize("NFC", str(name or ""))
    allowed_punctuation = set(" -_.()'")
    cleaned_characters = []
    for character in normalized:
        category = unicodedata.category(character)
        if character in "/\\:*?\"<>|" or category.startswith("C"):
            cleaned_characters.append(" ")
        elif character.isalnum() or character in allowed_punctuation:
            cleaned_characters.append(character)

    cleaned_name = re.sub(r"\s+", " ", "".join(cleaned_characters)).strip(" .")
    if not cleaned_name or cleaned_name in {".", ".."}:
        raise ValueError("Tên thư mục không có ký tự hợp lệ.")
    return cleaned_name


def _named_folder(value, label, recognized_labels, fallback):
    name = str(value or "").strip()
    if not name:
        name = fallback
    elif not any(name.casefold().startswith(prefix) for prefix in recognized_labels):
        name = f"{label} {name}"
    return sanitize_folder_name(name)


def build_sub_group_path(trung_doi, khau_tieu_doi, member_name):
    """Nhánh bên dưới đơn vị hoặc bên dưới 'Đã rời khỏi đơn vị'."""
    raw_team = str(trung_doi or "").strip()
    raw_squad = str(khau_tieu_doi or "").strip()
    member_folder = sanitize_folder_name(member_name or "chua_ro_thanh_vien")

    if raw_team.casefold() in ("cbộ", "c bộ", "cbo"):
        return [sanitize_folder_name("cbộ"), member_folder]

    team_name = _named_folder(
        raw_team, "Trung đội", ("trung đội",), "chua_ro_trung_doi"
    )
    if not raw_squad:
        return [team_name, member_folder]

    squad_name = _named_folder(
        raw_squad,
        "Tiểu đội",
        ("tiểu đội", "khẩu đội"),
        "chua_ro_khau_tieu_doi",
    )
    return [team_name, squad_name, member_folder]


def build_drive_folder_path(
    unit_code,
    trung_doi,
    khau_tieu_doi,
    member_name,
    *,
    departed=False,
):
    unit_name = sanitize_folder_name(unit_code or "c16e5")
    sub_path = build_sub_group_path(trung_doi, khau_tieu_doi, member_name)
    if departed:
        return [unit_name, sanitize_folder_name(DEPARTED_SIBLING_FOLDER)] + sub_path
    return [unit_name] + sub_path


def _credentials_path():
    if CREDENTIALS_FILE.is_file():
        return CREDENTIALS_FILE
    if CREDENTIALS_FALLBACK_FILE.is_file():
        return CREDENTIALS_FALLBACK_FILE
    raise FileNotFoundError(
        f"OAuth credentials file not found: {CREDENTIALS_FILE.name}"
    )


def _write_token(credentials):
    temporary_file = TOKEN_FILE.with_name(f".{TOKEN_FILE.name}.{uuid.uuid4().hex}.tmp")
    try:
        temporary_file.write_text(credentials.to_json(), encoding="utf-8")
        os.replace(temporary_file, TOKEN_FILE)
    finally:
        if temporary_file.exists():
            temporary_file.unlink()


def get_drive_service():
    try:
        credentials = None
        if TOKEN_FILE.is_file():
            credentials = Credentials.from_authorized_user_file(
                str(TOKEN_FILE), DRIVE_SCOPES
            )
            if not credentials.has_scopes(DRIVE_SCOPES):
                credentials = None

        if credentials and credentials.expired and credentials.refresh_token:
            credentials.refresh(Request())

        if not credentials or not credentials.valid:
            flow = InstalledAppFlow.from_client_secrets_file(
                str(_credentials_path()), DRIVE_SCOPES
            )
            credentials = flow.run_local_server(port=0, open_browser=True)

        _write_token(credentials)
        return build("drive", "v3", credentials=credentials, cache_discovery=False)
    except (
        GoogleAuthError,
        HttpError,
        httplib2.HttpLib2Error,
        OAuth2Error,
        OSError,
        RequestException,
        ValueError,
    ) as error:
        raise DriveHelperError(f"Google Drive authentication failed: {error}") from error


def _is_folder_alive(service, folder_id):
    if not folder_id:
        return False
    try:
        meta = service.files().get(
            fileId=folder_id,
            fields="id, trashed",
            supportsAllDrives=True,
        ).execute()
        return not meta.get("trashed", False)
    except HttpError as error:
        if error.resp is not None and error.resp.status == 404:
            return False
        raise


def _invalidate_folder_path_cache(cache, folder_path):
    if not cache:
        return
    safe_parts = [sanitize_folder_name(p) for p in folder_path]
    keys_to_drop = [
        key
        for key in cache
        if isinstance(key, tuple) and len(key) == 2 and key[1] in safe_parts
    ]
    for key in keys_to_drop:
        cache.pop(key, None)


def _find_existing_folder(service, safe_name, parent_id="root"):
    escaped_name = safe_name.replace("\\", "\\\\").replace("'", "\\'")
    query = (
        f"name = '{escaped_name}' and mimeType = '{FOLDER_MIME_TYPE}' "
        f"and trashed = false and '{parent_id}' in parents"
    )
    page_token = None
    while True:
        response = service.files().list(
            q=query,
            spaces="drive",
            pageSize=100,
            pageToken=page_token,
            orderBy="name",
            fields="nextPageToken, files(id, name)",
            supportsAllDrives=True,
            includeItemsFromAllDrives=True,
        ).execute()
        matches = response.get("files", [])
        if matches:
            return matches[0]["id"]
        page_token = response.get("nextPageToken")
        if not page_token:
            break
    return None


def find_existing_folder_path(service, folder_path, folder_cache=None):
    cache = folder_cache if folder_cache is not None else {}
    parent_id = "root"
    safe_path = []
    for folder_name in folder_path:
        safe_name = sanitize_folder_name(folder_name)
        cache_key = (parent_id, safe_name)
        folder_id = cache.get(cache_key)
        if folder_id is not None and not _is_folder_alive(service, folder_id):
            cache.pop(cache_key, None)
            folder_id = None
        if folder_id is None:
            folder_id = _find_existing_folder(service, safe_name, parent_id)
            if folder_id is None:
                return None
            cache[cache_key] = folder_id
        parent_id = folder_id
        safe_path.append(safe_name)
    if not safe_path:
        raise ValueError("Đường dẫn thư mục Google Drive không được để trống.")
    return parent_id


def ensure_anyone_reader(service, file_id):
    try:
        file_metadata = service.files().get(
            fileId=file_id,
            fields="id,mimeType,shortcutDetails",
            supportsAllDrives=True,
        ).execute()
        if file_metadata.get("mimeType") != FOLDER_MIME_TYPE:
            return False

        page_token = None
        while True:
            response = service.permissions().list(
                fileId=file_id,
                pageSize=100,
                pageToken=page_token,
                fields="nextPageToken,permissions(id,type,role)",
                supportsAllDrives=True,
            ).execute()
            for permission in response.get("permissions", []):
                if permission.get("type") == "anyone" and permission.get("role") in {
                    "reader",
                    "writer",
                    "owner",
                }:
                    return True
            page_token = response.get("nextPageToken")
            if not page_token:
                break

        service.permissions().create(
            fileId=file_id,
            body={"type": "anyone", "role": "reader"},
            fields="id,type,role",
            supportsAllDrives=True,
        ).execute()
        return True
    except (
        GoogleAuthError,
        HttpError,
        httplib2.HttpLib2Error,
        OAuth2Error,
        OSError,
        RequestException,
        ValueError,
        KeyError,
    ):
        logger.exception("Could not enable anyone-reader access for Drive item %s", file_id)
        return False


def find_or_create_folder(service, folder_name, parent_id="root", folder_cache=None):
    safe_name = sanitize_folder_name(folder_name)
    cache = folder_cache if folder_cache is not None else {}
    cache_key = (parent_id, safe_name)

    cached_id = cache.get(cache_key)
    if cached_id:
        if _is_folder_alive(service, cached_id):
            return cached_id
        cache.pop(cache_key, None)

    existing_id = _find_existing_folder(service, safe_name, parent_id=parent_id)
    if existing_id:
        cache[cache_key] = existing_id
        return existing_id

    created = service.files().create(
        body={
            "name": safe_name,
            "mimeType": FOLDER_MIME_TYPE,
            "parents": [parent_id],
        },
        fields="id",
        supportsAllDrives=True,
    ).execute()
    folder_id = created["id"]
    cache[cache_key] = folder_id
    return folder_id


def find_or_create_folder_path(service, folder_path, folder_cache=None):
    cache = folder_cache if folder_cache is not None else {}
    parent_id = "root"
    safe_path = []
    for folder_name in folder_path:
        safe_name = sanitize_folder_name(folder_name)
        parent_id = find_or_create_folder(
            service, safe_name, parent_id=parent_id, folder_cache=cache
        )
        safe_path.append(safe_name)
    if not safe_path:
        raise ValueError("Đường dẫn thư mục Google Drive không được để trống.")
    return parent_id, safe_path


def _find_folder_by_path(service, folder_path):
    curr_id = "root"
    for part in folder_path:
        safe_part = sanitize_folder_name(part)
        found_id = _find_existing_folder(service, safe_part, parent_id=curr_id)
        if not found_id:
            return None
        curr_id = found_id
    return curr_id


def move_member_folder(
    old_path,
    new_path,
    *,
    service=None,
    folder_cache=None,
):
    """
    Dời thư mục thành viên từ old_path sang new_path trên Google Drive.
    Giữ nguyên toàn bộ file bên trong và gỡ khỏi thư mục cha cũ.
    """
    drive_service = service or get_drive_service()
    cache = folder_cache if folder_cache is not None else {}

    safe_old = [sanitize_folder_name(p) for p in old_path]
    safe_new = [sanitize_folder_name(p) for p in new_path]
    if safe_old == safe_new:
        return {
            "moved": False,
            "source_path": "/".join(safe_old),
            "dest_path": "/".join(safe_new),
            "reason": "Đường dẫn không thay đổi.",
        }

    try:
        source_member_folder_id = _find_folder_by_path(drive_service, safe_old)
        if not source_member_folder_id:
            return {
                "moved": False,
                "source_path": "/".join(safe_old),
                "dest_path": "/".join(safe_new),
                "reason": "Không tìm thấy thư mục nguồn trên Google Drive.",
            }

        member_meta = drive_service.files().get(
            fileId=source_member_folder_id,
            fields="id, name, parents",
            supportsAllDrives=True,
        ).execute()
        old_parents = member_meta.get("parents", [])

        dest_parent_id, _ = find_or_create_folder_path(
            drive_service, safe_new[:-1], folder_cache=cache
        )
        dest_member_name = safe_new[-1]
        existing_dest_member_id = _find_existing_folder(
            drive_service, dest_member_name, parent_id=dest_parent_id
        )

        if existing_dest_member_id and existing_dest_member_id != source_member_folder_id:
            children_resp = drive_service.files().list(
                q=f"'{source_member_folder_id}' in parents and trashed = false",
                spaces="drive",
                pageSize=100,
                fields="files(id, name, parents)",
                supportsAllDrives=True,
                includeItemsFromAllDrives=True,
            ).execute()
            for child in children_resp.get("files", []):
                child_parents = ",".join(child.get("parents", []))
                drive_service.files().update(
                    fileId=child["id"],
                    addParents=existing_dest_member_id,
                    removeParents=child_parents,
                    fields="id, parents",
                    supportsAllDrives=True,
                ).execute()

            remove_str = ",".join(old_parents)
            drive_service.files().update(
                fileId=source_member_folder_id,
                removeParents=remove_str,
                body={"trashed": True},
                fields="id",
                supportsAllDrives=True,
            ).execute()
            final_folder_id = existing_dest_member_id
        else:
            remove_str = ",".join(old_parents)
            drive_service.files().update(
                fileId=source_member_folder_id,
                addParents=dest_parent_id,
                removeParents=remove_str,
                fields="id, name, parents",
                supportsAllDrives=True,
            ).execute()
            final_folder_id = source_member_folder_id

        cache[(dest_parent_id, dest_member_name)] = final_folder_id
        return {
            "moved": True,
            "folder_id": final_folder_id,
            "source_path": "/".join(safe_old),
            "dest_path": "/".join(safe_new),
        }
    except DriveHelperError:
        raise
    except (
        GoogleAuthError,
        HttpError,
        httplib2.HttpLib2Error,
        OAuth2Error,
        OSError,
        RequestException,
        ValueError,
        KeyError,
    ) as error:
        raise DriveHelperError(
            f"Google Drive move folder failed: {error}"
        ) from error


def move_member_to_departed_folder(
    unit_code,
    trung_doi,
    khau_tieu_doi,
    member_name,
    departed_folder_name=DEPARTED_SIBLING_FOLDER,
    *,
    service=None,
    folder_cache=None,
):
    """
    Chuyển thư mục thành viên từ:
      <unit_code> / <trung_doi> / [<khau_tieu_doi>] / <member_name>
    sang thư mục ngang hàng với Trung đội / cbộ bên trong <unit_code>:
      <unit_code> / Đã rời khỏi đơn vị / <trung_doi> / [<khau_tieu_doi>] / <member_name>
    """
    unit_clean = sanitize_folder_name(unit_code or "c16e5")
    sub_path = build_sub_group_path(trung_doi, khau_tieu_doi, member_name)
    old_path = [unit_clean] + sub_path
    new_path = [unit_clean, sanitize_folder_name(departed_folder_name)] + sub_path
    return move_member_folder(
        old_path, new_path, service=service, folder_cache=folder_cache
    )


def upload_file_to_drive(
    file_path,
    unit_code,
    trung_doi=None,
    khau_tieu_doi=None,
    member_name=None,
    *,
    departed=False,
    service=None,
    folder_cache=None,
):
    media_path = Path(file_path)
    if not media_path.is_file():
        raise FileNotFoundError(f"Media file not found: {media_path}")

    folder_path = build_drive_folder_path(
        unit_code, trung_doi, khau_tieu_doi, member_name, departed=departed
    )
    drive_service = service or get_drive_service()
    cache = folder_cache if folder_cache is not None else {}

    try:
        folder_id, safe_path = find_or_create_folder_path(
            drive_service, folder_path, folder_cache=cache
        )
        media_type = mimetypes.guess_type(media_path.name)[0] or "application/octet-stream"

        def _do_upload(target_folder_id):
            with media_path.open("rb") as media_stream:
                media_body = MediaIoBaseUpload(
                    media_stream, mimetype=media_type, resumable=True
                )
                return drive_service.files().create(
                    body={"name": media_path.name, "parents": [target_folder_id]},
                    media_body=media_body,
                    fields="id, name, webViewLink",
                    supportsAllDrives=True,
                ).execute()

        try:
            uploaded = _do_upload(folder_id)
        except HttpError as error:
            if error.resp is not None and error.resp.status == 404:
                _invalidate_folder_path_cache(cache, folder_path)
                folder_id, safe_path = find_or_create_folder_path(
                    drive_service, folder_path, folder_cache=cache
                )
                uploaded = _do_upload(folder_id)
            else:
                raise

        file_id = uploaded.get("id")
        web_view_link = uploaded.get("webViewLink")
        if not file_id:
            raise DriveHelperError("Google Drive không trả về mã file đã tải lên.")
        if not web_view_link:
            uploaded = drive_service.files().get(
                fileId=file_id, fields="id, webViewLink", supportsAllDrives=True
            ).execute()
            web_view_link = uploaded.get("webViewLink")
        if not web_view_link:
            raise DriveHelperError("Google Drive không trả về liên kết xem file.")
        return {
            "file_id": file_id,
            "webViewLink": web_view_link,
            "folder_id": folder_id,
            "folder_path": "/".join(safe_path),
        }
    except DriveHelperError:
        raise
    except (
        GoogleAuthError,
        HttpError,
        httplib2.HttpLib2Error,
        OAuth2Error,
        OSError,
        RequestException,
        ValueError,
        KeyError,
    ) as error:
        raise DriveHelperError(f"Google Drive upload failed: {error}") from error
    def get_drive_service_for_unit(unit_code: str):
        from drive_db import get_unit_refresh_token

    unit = (unit_code or "").strip().lower()
    refresh_token = get_unit_refresh_token(unit)
    if not refresh_token:
        raise DriveHelperError(
            f"Đơn vị '{unit}' chưa liên kết Google Drive. Hãy vào /drive/connect."
        )

    client_id = os.environ.get("GOOGLE_OAUTH_CLIENT_ID")
    client_secret = os.environ.get("GOOGLE_OAUTH_CLIENT_SECRET")
    if not client_id or not client_secret:
        raise DriveHelperError("Thiếu GOOGLE_OAUTH_CLIENT_ID hoặc GOOGLE_OAUTH_CLIENT_SECRET.")

    credentials = Credentials(
        token=None,
        refresh_token=refresh_token,
        token_uri="https://oauth2.googleapis.com/token",
        client_id=client_id,
        client_secret=client_secret,
        scopes=DRIVE_SCOPES,
    )
    credentials.refresh(Request())
    return build("drive", "v3", credentials=credentials, cache_discovery=False)