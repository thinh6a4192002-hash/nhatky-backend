import os
import psycopg2


def _get_conn():
    db_url = os.environ.get("DATABASE_URL")
    if not db_url:
        raise RuntimeError("Thiếu biến môi trường DATABASE_URL.")
    return psycopg2.connect(db_url)


def save_unit_refresh_token(unit_code: str, refresh_token: str, google_email: str | None = None):
    unit = (unit_code or "").strip().lower()
    if not unit or not refresh_token:
        raise ValueError("unit_code và refresh_token không được để trống.")
    with _get_conn() as conn:
        with conn.cursor() as cur:
            cur.execute(
                """
                INSERT INTO unit_drive_tokens (unit_code, google_email, refresh_token, updated_at)
                VALUES (%s, %s, %s, NOW())
                ON CONFLICT (unit_code) DO UPDATE
                SET refresh_token = EXCLUDED.refresh_token,
                    google_email = COALESCE(EXCLUDED.google_email, unit_drive_tokens.google_email),
                    updated_at = NOW();
                """,
                (unit, google_email, refresh_token),
            )


def get_unit_refresh_token(unit_code: str) -> str | None:
    unit = (unit_code or "").strip().lower()
    if not unit:
        return None
    with _get_conn() as conn:
        with conn.cursor() as cur:
            cur.execute(
                "SELECT refresh_token FROM unit_drive_tokens WHERE unit_code = %s;",
                (unit,),
            )
            row = cur.fetchone()
            return row[0] if row else None