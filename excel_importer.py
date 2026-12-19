import datetime
import re
import openpyxl

STATUS_ACTIVE = "Công tác tại đơn vị"
DEPARTED_STATUSES = {"Đã xuất ngũ", "Điều chuyển đơn vị", "Đã rời khỏi đơn vị"}
ALL_STATUSES = [
    "Công tác tại đơn vị",
    "Công tác QK",
    "Đi học",
    "Đi viện",
    "Đã xuất ngũ",
    "Điều chuyển đơn vị",
]

_PERSON_PROFILE_FIELDS = (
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
    "ghi_chu",
    "ngay_ve_don_vi",
    "ngay_roi_don_vi",
    "sdt",
)


def _clean_str(val):
    if val is None:
        return ""
    if isinstance(val, datetime.datetime):
        return val.strftime("%d/%m/%Y")
    if isinstance(val, datetime.date):
        return val.strftime("%d/%m/%Y")
    return " ".join(str(val).strip().split())


def _normalize_date_key(val):
    s = _clean_str(val)
    if not s:
        return ""
    for fmt in ("%d/%m/%Y", "%d-%m-%Y", "%Y-%m-%d", "%Y/%m/%d"):
        try:
            return datetime.datetime.strptime(s, fmt).strftime("%d/%m/%Y")
        except ValueError:
            continue
    return s.lower()


def _normalize_phone_key(val):
    s = _clean_str(val)
    if not s:
        return ""
    digits = re.sub(r"\D+", "", s)
    if digits.startswith("84") and len(digits) >= 10:
        digits = "0" + digits[2:]
    return digits or s.lower()


def _is_stt_number(val):
    if val is None:
        return False
    s = str(val).strip()
    if not s:
        return False
    try:
        int(float(s))
        return True
    except ValueError:
        return False


def _format_vietnamese_group_name(raw_text, kind="auto"):
    s = _clean_str(raw_text)
    if not s:
        return ""
    low = s.lower()

    if kind in ("auto", "khau_tieu_doi"):
        m_kd = re.match(r"^(?:khẩu\s*đội|khau\s*doi|k\s*đ|kđ|kd)\s*(.+)$", low)
        if m_kd:
            return f"Khẩu đội {m_kd.group(1).strip()}".strip()

        m_td = re.match(r"^(?:tiểu\s*đội|tieu\s*doi|t\s*đ|tđ)\s*(.+)$", low)
        if m_td:
            return f"Tiểu đội {m_td.group(1).strip()}".strip()

    if kind in ("auto", "trung_doi"):
        m_b = re.match(r"^(?:trung\s*đội|trung\s*doi|trungdoi)\s*(.+)$", low)
        if m_b:
            return f"Trung đội {m_b.group(1).strip()}".strip()

    if s.isupper():
        return s.capitalize()
    return s


def infer_status_from_row(ghi_chu, ngay_roi_don_vi):
    """
    Chỉ suy diễn trạng thái rời/nghỉ/công tác khi đúng ngữ cảnh;
    không nhầm 'qk' (quân khí viên) ở cột CHỨC VỤ thành trạng thái.
    """
    if _clean_str(ngay_roi_don_vi):
        return "Đã xuất ngũ"

    note_low = _clean_str(ghi_chu).lower()
    if "xuất ngũ" in note_low or "xuat ngu" in note_low:
        return "Đã xuất ngũ"
    if "điều chuyển" in note_low or "dieu chuyen" in note_low or "chuyển đơn vị" in note_low:
        return "Điều chuyển đơn vị"
    if "đi viện" in note_low or "di vien" in note_low or "nằm viện" in note_low or "bệnh viện" in note_low:
        return "Đi viện"
    if "đi học" in note_low or "di hoc" in note_low or "học tập" in note_low:
        return "Đi học"
    if "công tác qk" in note_low or "đi qk" in note_low or "quân khu" in note_low:
        return "Công tác QK"
    return STATUS_ACTIVE


def build_person_match_key(person):
    """Khóa nhận diện ổn định kể cả khi đổi Trung đội / Khẩu đội / Tiểu đội."""
    don_vi = _clean_str(person.get("don_vi")).lower()
    ho_ten = _clean_str(person.get("ho_ten")).lower()
    ngay_sinh = _normalize_date_key(person.get("ngay_sinh"))
    nhap_ngu = _clean_str(person.get("nhap_ngu")).lower()
    sdt = _normalize_phone_key(person.get("sdt"))
    if ngay_sinh or nhap_ngu or sdt:
        return (don_vi, ho_ten, ngay_sinh, nhap_ngu, sdt)
    return (don_vi, ho_ten)


def _merge_duplicate_excel_items(existing, incoming):
    merged = dict(existing)
    for field in ("trung_doi", "khau_tieu_doi", "don_vi", "trang_thai", *_PERSON_PROFILE_FIELDS):
        cur_val = _clean_str(merged.get(field))
        new_val = _clean_str(incoming.get(field))
        if not new_val:
            continue
        if field == "trung_doi" and new_val.casefold() == "cbộ" and cur_val:
            continue
        if field == "khau_tieu_doi" and "chưa rõ" in new_val.casefold() and cur_val:
            continue
        if not cur_val or field in ("trung_doi", "khau_tieu_doi", "trang_thai"):
            merged[field] = new_val
    merged["da_roi_don_vi"] = (
        merged.get("trang_thai") in DEPARTED_STATUSES
        or bool(_clean_str(merged.get("ngay_roi_don_vi")))
    )
    return merged


def _find_header_and_columns(rows):
    default_cols = {
        "stt": 0,
        "ho_ten": 1,
        "nhap_ngu": 2,
        "cap_bac": 3,
        "chuc_vu": 4,
        "ngay_sinh": 5,
        "dan_toc": 6,
        "ton_giao": 7,
        "van_hoa": 8,
        "doan_dang": 9,
        "ho_ten_cha": 10,
        "ho_ten_me": 11,
        "dia_chi_ap": 12,
        "dia_chi_xa": 13,
        "dia_chi_tinh": 14,
        "don_vi": 15,
        "ghi_chu": 16,
        "ngay_ve_don_vi": 17,
        "ngay_roi_don_vi": 18,
        "sdt": 19,
    }
    for r_idx, row in enumerate(rows[:10]):
        if not row:
            continue
        col_map = {}
        for c_idx, cell in enumerate(row):
            h = _clean_str(cell).lower()
            if not h:
                continue
            if h == "stt":
                col_map["stt"] = c_idx
            elif "họ và tên" in h or "ho va ten" in h or h in ("họ tên", "ho ten"):
                if "cha" not in h and "mẹ" not in h and "me" not in h:
                    col_map["ho_ten"] = c_idx
            elif "nhập ngũ" in h or "nhap ngu" in h:
                col_map["nhap_ngu"] = c_idx
            elif "cấp bậc" in h or "cap bac" in h:
                col_map["cap_bac"] = c_idx
            elif "chức vụ" in h or "chuc vu" in h:
                col_map["chuc_vu"] = c_idx
            elif "ngày sinh" in h or "năm sinh" in h or "nam sinh" in h:
                col_map["ngay_sinh"] = c_idx
            elif "dân tộc" in h or "dan toc" in h:
                col_map["dan_toc"] = c_idx
            elif "tôn giáo" in h or "ton giao" in h:
                col_map["ton_giao"] = c_idx
            elif "văn hóa" in h or "van hoa" in h:
                col_map["van_hoa"] = c_idx
            elif "đoàn đảng" in h or "doan dang" in h:
                col_map["doan_dang"] = c_idx
            elif "tên cha" in h or "ten cha" in h:
                col_map["ho_ten_cha"] = c_idx
            elif "tên mẹ" in h or "ten me" in h:
                col_map["ho_ten_me"] = c_idx
            elif h in ("ấp", "ap"):
                col_map["dia_chi_ap"] = c_idx
            elif "xã" in h or "phường" in h or "xa" in h or "phuong" in h:
                col_map["dia_chi_xa"] = c_idx
            elif "tỉnh" in h or "thành phố" in h or "tinh" in h or "thanh pho" in h:
                col_map["dia_chi_tinh"] = c_idx
            elif h in ("đơn vị", "don vi", "mã đơn vị", "ma don vi"):
                col_map["don_vi"] = c_idx
            elif "ghi chú" in h or "ghi chu" in h:
                col_map["ghi_chu"] = c_idx
            elif "ngày về" in h or "ngay ve" in h:
                col_map["ngay_ve_don_vi"] = c_idx
            elif "ngày rời" in h or "ngay roi" in h:
                col_map["ngay_roi_don_vi"] = c_idx
            elif "sđt" in h or "sdt" in h or "điện thoại" in h:
                col_map["sdt"] = c_idx

        if "ho_ten" in col_map:
            return r_idx, {**default_cols, **col_map}

    return 0, default_cols


def parse_excel_personnel(file_path, default_unit="", unassigned_folder="cbộ"):
    wb = openpyxl.load_workbook(file_path, data_only=True)

    target_ws = None
    for name in wb.sheetnames:
        ws = wb[name]
        if ws.max_row >= 4 and ws.max_column >= 2:
            target_ws = ws
            break

    if target_ws is None:
        return [], {
            "imported": 0,
            "active": 0,
            "departed": 0,
            "duplicate_names": [],
            "skipped_empty": 0,
            "deduped_in_file": 0,
        }

    rows = list(target_ws.iter_rows(values_only=True))
    header_row_idx, col_map = _find_header_and_columns(rows)

    current_trung_doi = None
    current_khau_tieu_doi = None
    raw_items = []
    skipped_empty = 0

    for row in rows[header_row_idx + 1 :]:
        if not row or all(_clean_str(c) == "" for c in row):
            skipped_empty += 1
            continue

        def at(key, fallback=""):
            idx = col_map.get(key)
            if idx is None or idx >= len(row):
                return fallback
            val = _clean_str(row[idx])
            return val if val else fallback

        stt_raw = at("stt")
        ho_ten = at("ho_ten")
        a_col = _clean_str(row[0]) if len(row) > 0 else ""

        if not _is_stt_number(stt_raw) and a_col and not ho_ten:
            lower_a = a_col.casefold()
            compact_a = re.sub(
                r"[^a-zàáạảãâầấậẩẫăằắặẳẵèéẹẻẽêềếệểễìíịỉĩòóọỏõôồốộổỗơờớợởỡùúụủũưừứựửữỳýỵỷỹđ0-9]",
                "",
                lower_a,
            )
            if "đạiđội" in compact_a or "daidoi" in compact_a:
                continue
            if "trungđội" in compact_a or "trungdoi" in compact_a:
                current_trung_doi = _format_vietnamese_group_name(a_col, "trung_doi")
                current_khau_tieu_doi = None
                continue
            if (
                "khẩuđội" in compact_a
                or "khaudoi" in compact_a
                or "tiểuđội" in compact_a
                or "tieudoi" in compact_a
                or re.match(r"^(k\s*đ|kd|t\s*đ|td)\s*\d+", lower_a)
            ):
                current_khau_tieu_doi = _format_vietnamese_group_name(a_col, "khau_tieu_doi")
                continue
            skipped_empty += 1
            continue

        if not ho_ten:
            skipped_empty += 1
            continue

        don_vi = at("don_vi") or _clean_str(default_unit) or "c16e5"
        cap_bac = at("cap_bac")
        chuc_vu = at("chuc_vu")
        ghi_chu = at("ghi_chu")
        ngay_roi = at("ngay_roi_don_vi")
        ngay_sinh = _normalize_date_key(at("ngay_sinh"))
        sdt = _normalize_phone_key(at("sdt"))
        trang_thai = infer_status_from_row(ghi_chu, ngay_roi)
        da_roi_don_vi = trang_thai in DEPARTED_STATUSES or bool(ngay_roi)

        if current_trung_doi is None and current_khau_tieu_doi is None:
            trung_doi_val = unassigned_folder
            khau_tieu_doi_val = ""
        else:
            trung_doi_val = current_trung_doi or "Chưa rõ trung đội"
            khau_tieu_doi_val = current_khau_tieu_doi or "Chưa rõ khẩu/tiểu đội"

        dia_chi_parts = [at("dia_chi_ap"), at("dia_chi_xa"), at("dia_chi_tinh")]
        dia_chi = ", ".join([p for p in dia_chi_parts if p])

        raw_items.append({
            "stt": int(float(stt_raw)) if _is_stt_number(stt_raw) else len(raw_items) + 1,
            "ho_ten": ho_ten,
            "trung_doi": trung_doi_val,
            "khau_tieu_doi": khau_tieu_doi_val,
            "don_vi": don_vi,
            "nhap_ngu": at("nhap_ngu"),
            "cap_bac": cap_bac,
            "chuc_vu": chuc_vu,
            "ngay_sinh": ngay_sinh,
            "dan_toc": at("dan_toc"),
            "ton_giao": at("ton_giao"),
            "van_hoa": at("van_hoa"),
            "doan_dang": at("doan_dang"),
            "ho_ten_cha": at("ho_ten_cha"),
            "ho_ten_me": at("ho_ten_me"),
            "dia_chi": dia_chi,
            "ghi_chu": ghi_chu,
            "ngay_ve_don_vi": at("ngay_ve_don_vi"),
            "ngay_roi_don_vi": ngay_roi,
            "sdt": sdt,
            "trang_thai": trang_thai,
            "da_roi_don_vi": da_roi_don_vi,
        })

    # Khử trùng lặp ngay trong cùng file Excel theo khóa nhận diện
    deduped_items = []
    index_by_key = {}
    deduped_in_file = 0
    for item in raw_items:
        key = build_person_match_key(item)
        if key in index_by_key:
            pos = index_by_key[key]
            deduped_items[pos] = _merge_duplicate_excel_items(deduped_items[pos], item)
            deduped_in_file += 1
        else:
            index_by_key[key] = len(deduped_items)
            deduped_items.append(item)

    name_totals = {}
    for item in deduped_items:
        key = (item["don_vi"].lower(), item["ho_ten"].lower())
        name_totals[key] = name_totals.get(key, 0) + 1

    seen_index = {}
    duplicate_names = []
    for item in deduped_items:
        key = (item["don_vi"].lower(), item["ho_ten"].lower())
        is_dup = name_totals[key] > 1
        item["is_duplicate_name"] = is_dup
        if is_dup:
            seen_index[key] = seen_index.get(key, 0) + 1
            extra = item["khau_tieu_doi"] or item["nhap_ngu"] or item["ngay_sinh"] or f"#{seen_index[key]}"
            item["drive_folder_name"] = f"{item['ho_ten']} ({extra})"
            item["display_label"] = f"{item['ho_ten']} — {item['trung_doi']} / {extra}"
            if item["ho_ten"] not in duplicate_names:
                duplicate_names.append(item["ho_ten"])
        else:
            item["drive_folder_name"] = item["ho_ten"]
            item["display_label"] = item["ho_ten"]

    active_count = sum(1 for x in deduped_items if not x["da_roi_don_vi"])
    departed_count = sum(1 for x in deduped_items if x["da_roi_don_vi"])

    return deduped_items, {
        "imported": len(deduped_items),
        "active": active_count,
        "departed": departed_count,
        "duplicate_names": duplicate_names,
        "skipped_empty": skipped_empty,
        "deduped_in_file": deduped_in_file,
    }