# @title **UGC NET ENS CBT Quiz with Username Login, Supabase Storage and Autosave**
# NTA UGC NET Environmental Sciences (Paper-II) Real-Time CBT Quiz App
# - Question bank and figures from a PRIVATE Supabase Storage bucket, cached in memory
# - Username + password accounts in schema "quiz": admin approval, expiry, lockout, reset PIN
# - Strict single session per user; a cookie keeps the login across page refresh
# - Attempts autosaved: up to 5 unfinished, resume, discard, submit (locked), history
# - Unit-wise or Year-wise, Practice Mode and NTA CBT Mock Mode, passage-safe shuffling

from __future__ import annotations

import csv
import hashlib
import html
import io
import json
import random
import re
import secrets
import time
from collections import defaultdict
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any

import psycopg
import psycopg_pool
import streamlit as st
from psycopg.rows import dict_row
from psycopg.types.json import Jsonb
from streamlit_cookies_controller import CookieController
from supabase import create_client

# ---------------------------------------------------------------------------
# Page Configuration & Settings
# ---------------------------------------------------------------------------
st.set_page_config(
    page_title="UGC NET Environmental Science — CBT Quiz",
    page_icon="🌿",
    layout="wide",
    initial_sidebar_state="collapsed",
)

# Supabase: Secrets section [supabase] with url, secret_key, db_url
SECRETS_SECTION = "supabase"
DB_SCHEMA = "quiz"
STORAGE_BUCKET = "quiz-data"          # PRIVATE bucket
QUIZ_OBJECT_PATH = "all_units_quiz.json"
FIGURES_PREFIX = "figures"
DATA_CACHE_TTL_SEC = 6 * 3600         # re-download data from Storage at most every 6 hours
POOL_MIN_SIZE = 1
POOL_MAX_SIZE = 6
POOL_TIMEOUT_S = 15
CONNECT_TIMEOUT_S = 10

# Accounts and sessions
IST = timezone(timedelta(hours=5, minutes=30))
COOKIE_NAME = "ugcnet_quiz_session"
COOKIE_DAYS = 30
SESSION_RECHECK_S = 30                # session re-validated at most this often
USERNAME_PATTERN = r"[a-z0-9_]{3,30}"
MIN_PASSWORD_LEN = 6
MAX_DISPLAY_NAME_LEN = 60
MAX_FAILED_LOGINS = 5
LOCK_MINUTES = 15
RESET_PIN_HOURS = 3
RESET_PIN_DIGITS = 6
ENDED_SESSION_KEEP_DAYS = 7

# Attempts
MAX_OPEN_ATTEMPTS = 5                 # keep equal to the limit in quiz_setup.sql
HISTORY_LIMIT = 200

NETWORK_ERRORS = (psycopg.OperationalError, psycopg_pool.PoolTimeout)

IMG_TAG_RE = re.compile(r"!\[([^\]]*)\]\(([^)]+)\)")

MONTH_ORDER = {
    "JAN": 1, "FEB": 2, "MAR": 3, "APR": 4, "MAY": 5, "JUN": 6,
    "JUNE": 6, "JUL": 7, "JULY": 7, "AUG": 8, "SEP": 9, "SEPT": 9,
    "OCT": 10, "NOV": 11, "DEC": 12,
}

# ---------------------------------------------------------------------------
# Compact NTA CBT Styling (Minimises Vertical Scrolling)
# ---------------------------------------------------------------------------
CUSTOM_CSS = """
<style>
/* Tighten overall page spacing */
.block-container {
    padding-top: 0.75rem !important;
    padding-bottom: 0.6rem !important;
    padding-left: 1.4rem !important;
    padding-right: 1.4rem !important;
    max-width: 100%;
}
header[data-testid="stHeader"] {
    height: 2.2rem;
    background: transparent !important;
}
/* Hide top-right Fork, GitHub icon, Deploy & 3-dot menu (keeps left >> sidebar toggle) */
[data-testid="stToolbar"],
[data-testid="stToolbarActions"],
[data-testid="stDecoration"],
[data-testid="stAppDeployButton"],
#MainMenu,
footer {
    display: none !important;
    visibility: hidden !important;
}
/* Hide bottom-right Streamlit & creator badges when rendered in app DOM */
[class*="viewerBadge"],
[class*="profileContainer"],
[data-testid="manage-app-button"] {
    display: none !important;
    visibility: hidden !important;
}
[data-testid="stVerticalBlock"] {
    gap: 0.45rem;
}
hr {
    margin: 0.45rem 0 !important;
}

/* Compact NTA Header Banner */
.nta-header {
    background: linear-gradient(90deg, #1b365d 0%, #274c77 100%);
    color: #ffffff;
    padding: 9px 18px;
    border-radius: 8px;
    margin-bottom: 6px;
    display: flex;
    justify-content: space-between;
    align-items: center;
    flex-wrap: wrap;
    gap: 8px;
    box-shadow: 0 2px 6px rgba(27, 54, 93, 0.16);
}
.nta-title {
    font-size: 1.12rem;
    font-weight: 700;
    letter-spacing: 0.2px;
    line-height: 1.2;
}
.nta-sub {
    font-size: 0.80rem;
    color: #dbeafe;
    margin-top: 1px;
}
.nta-badges {
    display: flex;
    gap: 6px;
    flex-wrap: wrap;
}
.nta-pill {
    background: rgba(255, 255, 255, 0.16);
    border: 1px solid rgba(255, 255, 255, 0.28);
    padding: 3px 10px;
    border-radius: 999px;
    font-size: 0.78rem;
    font-weight: 600;
    color: #ffffff;
}

/* Compact Question Meta Bar */
.q-meta-bar {
    background: #f1f5f9;
    border-left: 4px solid #1b365d;
    padding: 6px 12px;
    border-radius: 6px;
    margin-bottom: 4px;
    display: flex;
    justify-content: space-between;
    align-items: center;
    flex-wrap: wrap;
    gap: 6px;
}
.q-num-label {
    font-size: 0.96rem;
    font-weight: 700;
    color: #0f172a;
}
.meta-tag {
    display: inline-block;
    padding: 2px 8px;
    border-radius: 999px;
    font-size: 0.74rem;
    font-weight: 600;
    margin-left: 4px;
}
.tag-unit { background: #dbeafe; color: #1e3a8a; }
.tag-exam { background: #fef3c7; color: #92400e; }
.tag-marks { background: #dcfce7; color: #166534; }
.tag-review { background: #ede9fe; color: #5b21b6; }
.tag-passage { background: #fce7f3; color: #9d174d; }

/* Compact Feedback Panels */
.fb-correct {
    background: #ecfdf5;
    border-left: 4px solid #16a34a;
    border-radius: 6px;
    padding: 8px 12px;
    margin-top: 4px;
    margin-bottom: 4px;
    color: #14532d;
    font-size: 0.90rem;
    font-weight: 600;
}
.fb-wrong {
    background: #fef2f2;
    border-left: 4px solid #dc2626;
    border-radius: 6px;
    padding: 8px 12px;
    margin-top: 4px;
    margin-bottom: 4px;
    color: #7f1d1d;
    font-size: 0.90rem;
    font-weight: 600;
}
.exp-title {
    font-size: 0.84rem;
    font-weight: 700;
    color: #1e3a8a;
    text-transform: uppercase;
    letter-spacing: 0.4px;
    margin-bottom: 4px;
}

/* Compact Palette Legend */
.legend-grid {
    display: grid;
    grid-template-columns: 1fr 1fr;
    gap: 4px;
    margin-bottom: 6px;
    font-size: 0.74rem;
}
.legend-item {
    display: flex;
    align-items: center;
    gap: 5px;
    background: #f8fafc;
    border: 1px solid #e2e8f0;
    border-radius: 5px;
    padding: 3px 6px;
}
.dot {
    width: 10px;
    height: 10px;
    border-radius: 3px;
    display: inline-block;
    flex-shrink: 0;
}
.dot-ans { background: #16a34a; }
.dot-notans { background: #dc2626; }
.dot-rev { background: #7c3aed; }
.dot-ansrev { background: #2563eb; }
.dot-unvis { background: #94a3b8; }

/* Tight Radio Options */
div[role="radiogroup"] {
    gap: 0.25rem !important;
}
div[role="radiogroup"] label {
    background: #f8fafc;
    border: 1px solid #e2e8f0;
    border-radius: 6px;
    padding: 6px 12px;
    margin-bottom: 2px;
    font-size: 0.92rem;
    transition: border-color 0.15s ease, background-color 0.15s ease;
}
div[role="radiogroup"] label:hover {
    border-color: #2563eb;
    background: #eff6ff;
}

/* Slightly tighter metrics */
[data-testid="stMetric"] {
    padding: 4px 8px;
}
[data-testid="stMetricLabel"] {
    font-size: 0.78rem;
}
[data-testid="stMetricValue"] {
    font-size: 1.35rem;
}
</style>
"""
st.markdown(CUSTOM_CSS, unsafe_allow_html=True)
st.markdown("<style>.st-key-cookie_box { position: absolute; height: 0; overflow: hidden; }</style>",
            unsafe_allow_html=True)
cookie_box = st.container(key="cookie_box")  # hidden holder for the cookie helper (as in the GT app)


# ---------------------------------------------------------------------------
# Database (direct Postgres pool, as in the GT app) and Storage (secret key, server only)
# ---------------------------------------------------------------------------
def read_settings() -> dict[str, str]:
    try:
        cfg = dict(st.secrets[SECRETS_SECTION])
    except Exception:
        cfg = {}
    missing = [k for k in ("url", "secret_key", "db_url") if not cfg.get(k)]
    if missing:
        st.error(
            f"Settings missing in Secrets `[{SECRETS_SECTION}]`: {', '.join(missing)}. "
            "Add them to `.streamlit/secrets.toml` (locally) or **App Settings → Secrets** on Streamlit Cloud."
        )
        st.stop()
    return cfg


def _configure_conn(conn: psycopg.Connection) -> None:
    conn.execute(f"set search_path to {DB_SCHEMA}, public, extensions")
    conn.commit()


@st.cache_resource(show_spinner=False)
def _cached_pool(_db_url: str) -> psycopg_pool.ConnectionPool:
    return psycopg_pool.ConnectionPool(
        _db_url, min_size=POOL_MIN_SIZE, max_size=POOL_MAX_SIZE, open=True, configure=_configure_conn,
        check=psycopg_pool.ConnectionPool.check_connection, timeout=POOL_TIMEOUT_S,
        kwargs={"row_factory": dict_row, "connect_timeout": CONNECT_TIMEOUT_S, "prepare_threshold": None},
    )


def get_pool() -> psycopg_pool.ConnectionPool:
    return _cached_pool(read_settings()["db_url"])


@st.cache_resource(show_spinner=False)
def _cached_bucket(url: str, _secret_key: str):
    return create_client(url, _secret_key).storage.from_(STORAGE_BUCKET)


def get_bucket():
    cfg = read_settings()
    return _cached_bucket(cfg["url"], cfg["secret_key"])


def db_all(sql: str, params: Any = None) -> list[dict[str, Any]]:
    with get_pool().connection() as conn:
        return conn.execute(sql, params).fetchall()


def db_one(sql: str, params: Any = None) -> dict[str, Any] | None:
    rows = db_all(sql, params)
    return rows[0] if rows else None


def db_exec(sql: str, params: Any = None) -> int:
    with get_pool().connection() as conn:
        return conn.execute(sql, params).rowcount


# ---------------------------------------------------------------------------
# Flash Messages & Cookies (cookie keeps the login across page refresh)
# ---------------------------------------------------------------------------
def flash(kind: str, msg: str) -> None:
    st.session_state.flash.append((kind, msg))


def show_flash() -> None:
    for kind, msg in st.session_state.flash:
        getattr(st, kind)(msg)
    st.session_state.flash = []


def token_hash(token: str) -> str:
    return hashlib.sha256(token.encode()).hexdigest()


def cookie_secure() -> bool:
    return str(st.context.url or "").startswith("https")


def write_cookie(value: str, max_age: int, expires: datetime) -> None:
    with cookie_box:
        try:
            CookieController(key="cookie_ctl").set(COOKIE_NAME, value, max_age=max_age, expires=expires,
                                                   same_site="lax", secure=cookie_secure())
        except TypeError:
            pass  # the helper's local copy can be empty; the browser cookie is already written


def set_cookie(token: str) -> None:
    write_cookie(token, COOKIE_DAYS * 86400, datetime.now() + timedelta(days=COOKIE_DAYS))


def clear_cookie() -> None:
    write_cookie("", 0, datetime.now() - timedelta(days=1))


def read_cookie() -> str | None:
    token = st.context.cookies.get(COOKIE_NAME)
    if isinstance(token, str) and token:
        return token
    with cookie_box:  # fallback: ask the browser directly (answers on the next rerun)
        cookies = CookieController(key="cookie_ctl").getAll()
    token = cookies.get(COOKIE_NAME) if isinstance(cookies, dict) else None
    return token if isinstance(token, str) and token else None


# ---------------------------------------------------------------------------
# Accounts: Login, Single Session, Registration, Reset PIN
# ---------------------------------------------------------------------------
SESSION_SQL = """
update quiz.sessions s set last_seen = now()
from quiz.users u
where s.token_hash = %s and s.end_reason is null and u.id = s.user_id
  and u.status = 'active' and (u.role = 'admin' or u.expires_at > now())
returning u.id, u.username, u.display_name, u.role, u.expires_at
"""

SESSION_END_SQL = """
select s.end_reason, u.status, u.expires_at
from quiz.sessions s join quiz.users u on u.id = s.user_id
where s.token_hash = %s
"""

LOGIN_SQL = """
select id, username, display_name, role, status, expires_at, locked_until,
       (password_hash = crypt(%s, password_hash)) as ok
from quiz.users where username = %s
"""

END_MESSAGES = {
    "replaced": "You were logged out because you signed in elsewhere.",
    "admin": "You were logged out by the administrator.",
    "password_reset": "Your password was changed. Please log in again.",
    "logout": "You have logged out.",
    "missing": "Your session has ended. Please log in again.",
    "inactive": "This account is inactive. Please contact the administrator.",
}


class SessionLost(Exception):
    pass


def expired_message(expires_at: datetime) -> str:
    return f"Your access expired on {expires_at.astimezone(IST):%d %b %Y}. Please contact the administrator."


def session_end_message(token: str) -> str:
    row = db_one(SESSION_END_SQL, (token_hash(token),))
    if row is None:
        return END_MESSAGES["missing"]
    if row["end_reason"]:
        return END_MESSAGES.get(row["end_reason"], END_MESSAGES["missing"])
    if row["status"] != "active":
        return END_MESSAGES["inactive"]
    return expired_message(row["expires_at"])


def load_session(token: str) -> tuple[dict[str, Any] | None, str]:
    row = db_one(SESSION_SQL, (token_hash(token),))
    if row:
        return {**row, "token": token}, ""
    return None, session_end_message(token)


def normalize_username(username: str) -> str:
    return (username or "").strip().lower()


def clean_display_name(raw_name: str) -> str:
    return re.sub(r"[^\w .\-]", "", raw_name or "").strip()[:MAX_DISPLAY_NAME_LEN]


def bump_failed(conn: psycopg.Connection, user_id: int) -> None:
    conn.execute(
        """update quiz.users set
             locked_until = case when failed_logins + 1 >= %s then now() + make_interval(mins => %s) else locked_until end,
             failed_logins = case when failed_logins + 1 >= %s then 0 else failed_logins + 1 end
           where id = %s""",
        (MAX_FAILED_LOGINS, LOCK_MINUTES, MAX_FAILED_LOGINS, user_id),
    )


def locked_message(row: dict[str, Any]) -> str | None:
    if row["locked_until"] and row["locked_until"] > datetime.now(timezone.utc):
        return f"Too many wrong attempts. Account locked until {row['locked_until'].astimezone(IST):%H:%M} IST."
    return None


def check_password(username: str, password: str) -> tuple[dict[str, Any] | None, str | None]:
    with get_pool().connection() as conn:
        row = conn.execute(LOGIN_SQL, (password, username)).fetchone()
        if row is None:
            return None, "Invalid username or password."
        if locked_message(row):
            return None, locked_message(row)
        if not row["ok"]:
            bump_failed(conn, row["id"])
            return None, "Invalid username or password."
    if row["status"] == "pending":
        return None, "Your registration is waiting for admin approval."
    if row["status"] != "active":
        return None, END_MESSAGES["inactive"]
    if row["role"] != "admin" and row["expires_at"] <= datetime.now(timezone.utc):
        return None, expired_message(row["expires_at"])
    return row, None


def open_session(user_id: int, force: bool) -> tuple[str | None, str]:
    # Strict single session: refuses while another session is live, unless the user chose "Continue here"
    token = secrets.token_urlsafe(32)
    with get_pool().connection() as conn:
        user = conn.execute(
            "select id from quiz.users where id = %s and status = 'active' "
            "and (role = 'admin' or expires_at > now()) for update",
            (user_id,),
        ).fetchone()
        if user is None:
            return None, "inactive"
        live = conn.execute("select count(*) as n from quiz.sessions where user_id = %s and end_reason is null",
                            (user_id,)).fetchone()["n"]
        if live and not force:
            return None, "busy"
        conn.execute("update quiz.sessions set end_reason = 'replaced', ended_at = now() "
                     "where user_id = %s and end_reason is null", (user_id,))
        conn.execute("delete from quiz.sessions where user_id = %s and ended_at < now() - make_interval(days => %s)",
                     (user_id, ENDED_SESSION_KEEP_DAYS))
        conn.execute("insert into quiz.sessions (user_id, token_hash) values (%s, %s)", (user_id, token_hash(token)))
        conn.execute("update quiz.users set failed_logins = 0, locked_until = null, last_login_at = now() where id = %s",
                     (user_id,))
    return token, ""


def validate_new_account(username: str, password: str, confirm: str) -> str | None:
    if not re.fullmatch(USERNAME_PATTERN, username):
        return "Username: 3 to 30 characters, only small letters, digits and _ ."
    if len(password) < MIN_PASSWORD_LEN:
        return f"Password must be at least {MIN_PASSWORD_LEN} characters."
    if password != confirm:
        return "The two passwords do not match."
    return None


def register_user(username: str, full_name: str, password: str) -> str | None:
    try:
        db_exec(
            """insert into quiz.users (username, password_hash, display_name, role, status)
               values (%s, crypt(%s, gen_salt('bf', 10)), %s, 'user', 'pending')""",
            (username, password, full_name),
        )
    except psycopg.errors.UniqueViolation:
        return "This username is already taken. Choose another."
    return None


def reset_with_pin(username: str, pin: str, password: str) -> str | None:
    with get_pool().connection() as conn:
        row = conn.execute(
            """select id, locked_until, coalesce(reset_pin_expires > now(), false) as pin_live,
                      coalesce(reset_pin_hash = crypt(%s, reset_pin_hash), false) as pin_ok
               from quiz.users where username = %s and status = 'active'""",
            (pin, username),
        ).fetchone()
        if row is None:
            return "Invalid username or PIN."
        if locked_message(row):
            return locked_message(row)
        if not row["pin_live"] or not row["pin_ok"]:
            bump_failed(conn, row["id"])
            return "Invalid or expired PIN. Ask the admin for a new one."
        conn.execute(
            """update quiz.users set password_hash = crypt(%s, gen_salt('bf', 10)), reset_pin_hash = null,
                 reset_pin_expires = null, failed_logins = 0, locked_until = null where id = %s""",
            (password, row["id"]),
        )
        conn.execute("update quiz.sessions set end_reason = 'password_reset', ended_at = now() "
                     "where user_id = %s and end_reason is null", (row["id"],))
    return None


def set_auth_view(view: str) -> None:
    st.session_state.auth_view = view


def render_brand_header() -> None:
    st.markdown(
        """
        <div class="nta-header">
            <div>
                <div class="nta-title">NTA UGC NET — Environmental Sciences (Paper-II)</div>
                <div class="nta-sub">Real-Time CBT &amp; PYQ Practice Portal</div>
            </div>
            <div class="nta-badges">
                <span class="nta-pill">🔒 Authorized Access</span>
            </div>
        </div>
        """,
        unsafe_allow_html=True,
    )


def render_register() -> None:
    st.subheader("Register")
    with st.form("register_form"):
        username = st.text_input("Username (small letters, digits, _)", autocomplete="off")
        full_name = st.text_input("Full name")
        password = st.text_input(f"Password (min {MIN_PASSWORD_LEN} characters)", type="password")
        confirm = st.text_input("Confirm password", type="password")
        submitted = st.form_submit_button("Register", type="primary", width="stretch")
    st.button("Back to login", on_click=set_auth_view, args=("login",), type="tertiary")
    if submitted:
        username = normalize_username(username)
        name = clean_display_name(full_name)
        error = validate_new_account(username, password, confirm) or (None if name else "Enter your full name.")
        if not error:
            try:
                error = register_user(username, name, password)
            except NETWORK_ERRORS:
                error = "Cannot reach the database. Check the network and try again."
        if error:
            st.error(error)
        else:
            st.session_state.auth_view = "login"
            flash("success", f"Registered as {username}. You can log in after the admin approves your account.")
            st.rerun()
    st.stop()


def render_reset() -> None:
    st.subheader("Reset password")
    with st.form("reset_form"):
        st.caption(f"Ask the admin for a reset PIN. It works once and expires after {RESET_PIN_HOURS} hours.")
        username = st.text_input("Username", autocomplete="username")
        pin = st.text_input("Reset PIN", max_chars=RESET_PIN_DIGITS)
        password = st.text_input(f"New password (min {MIN_PASSWORD_LEN} characters)", type="password")
        confirm = st.text_input("Confirm new password", type="password")
        submitted = st.form_submit_button("Set new password", type="primary", width="stretch")
    st.button("Back to login", on_click=set_auth_view, args=("login",), type="tertiary")
    if submitted:
        username = normalize_username(username)
        error = validate_new_account(username or "xxx", password, confirm) if username else "Enter your username."
        if not error and not pin.strip():
            error = "Enter the reset PIN."
        if not error:
            try:
                error = reset_with_pin(username, pin.strip(), password)
            except NETWORK_ERRORS:
                error = "Cannot reach the database. Check the network and try again."
        if error:
            st.error(error)
        else:
            st.session_state.auth_view = "login"
            flash("success", "Password changed. Log in with your new password.")
            st.rerun()
    st.stop()


def cancel_pending_login() -> None:
    st.session_state.pending_login = None


def render_login() -> dict[str, Any]:
    box = st.empty()
    submitted = continue_here = False
    with box.container():
        render_brand_header()
        _, mid, _ = st.columns([1, 1.4, 1])
        with mid:
            show_flash()
            with st.container(border=True):
                if st.session_state.auth_view == "register":
                    render_register()
                if st.session_state.auth_view == "reset":
                    render_reset()
                st.subheader("🔑 Candidate Login")
                with st.form("login_form"):
                    username = st.text_input("Username", autocomplete="username")
                    password = st.text_input("Password", type="password", autocomplete="current-password")
                    submitted = st.form_submit_button("Sign In", type="primary", width="stretch")
                c1, c2 = st.columns(2)
                c1.button("Register", on_click=set_auth_view, args=("register",), type="tertiary")
                c2.button("Forgot password", on_click=set_auth_view, args=("reset",), type="tertiary")
                pending = st.session_state.pending_login
                if pending and not submitted:
                    st.warning("This account is active on another device or browser. "
                               "Continue here? The other session will be logged out.")
                    b1, b2 = st.columns(2)
                    continue_here = b1.button("Continue here", type="primary", width="stretch")
                    b2.button("Cancel", on_click=cancel_pending_login, width="stretch")
            msg_slot = st.empty()
    if not submitted and not continue_here:
        st.stop()

    try:
        if submitted:
            st.session_state.pending_login = None
            if not username.strip() or not password:
                msg_slot.error("Enter both username and password.")
                st.stop()
            row, err = check_password(normalize_username(username), password)
            if err:
                msg_slot.error(err)
                st.stop()
            token, reason = open_session(row["id"], force=False)
            if reason == "busy":
                st.session_state.pending_login = row
                st.rerun()
        else:
            row = st.session_state.pending_login
            token, reason = open_session(row["id"], force=True)
    except NETWORK_ERRORS:
        msg_slot.error("Cannot reach the database. Check the network and try again.")
        st.stop()
    if not token:
        st.session_state.pending_login = None
        msg_slot.error(END_MESSAGES["inactive"])
        st.stop()

    box.empty()
    set_cookie(token)
    auth = {k: row[k] for k in ("id", "username", "display_name", "role", "expires_at")}
    auth["token"] = token
    st.session_state.auth = auth
    st.session_state.pending_login = None
    st.session_state.logged_out = False
    st.session_state.session_checked_at = time.time()
    st.session_state.stage = "setup"
    return auth


def end_local_session(msg: str, kind: str = "warning") -> None:
    clear_cookie()
    for key in [k for k in st.session_state.keys() if k != "cookie_ctl"]:
        del st.session_state[key]
    init_state()
    st.session_state.logged_out = True
    flash(kind, msg)


def login_gate() -> dict[str, Any]:
    auth = st.session_state.auth
    try:
        if auth is None and not st.session_state.logged_out:
            token = read_cookie()
            if token:
                auth, msg = load_session(token)
                if auth is None:
                    end_local_session(msg)
                else:
                    st.session_state.auth = auth
                    st.session_state.session_checked_at = time.time()
        elif auth and time.time() - st.session_state.session_checked_at > SESSION_RECHECK_S:
            fresh, msg = load_session(auth["token"])
            if fresh is None:
                auth = None
                end_local_session(msg)
            else:
                st.session_state.auth = auth = fresh
                st.session_state.session_checked_at = time.time()
    except NETWORK_ERRORS:
        if auth is None:
            st.error("Cannot reach the database. Check the network and reload the page.")
            st.stop()
    return auth if auth else render_login()


def request_logout() -> None:
    st.session_state.do_logout = True


def run_logout(auth: dict[str, Any]) -> None:
    if not st.session_state.do_logout:
        return
    st.session_state.do_logout = False
    try:
        db_exec("update quiz.sessions set end_reason = 'logout', ended_at = now() "
                "where token_hash = %s and end_reason is null", (token_hash(auth["token"]),))
    except NETWORK_ERRORS:
        flash("error", "Cannot reach the database. Logout needs a connection.")
        return
    end_local_session("Logged out.", kind="success")
    render_login()
    st.stop()

# ---------------------------------------------------------------------------
# Data Loading (Private Supabase Storage, in-memory cache), Shuffling & Formatting
# ---------------------------------------------------------------------------
@st.cache_data(show_spinner="Loading question bank...", ttl=DATA_CACHE_TTL_SEC)
def load_quiz_bank() -> dict[str, Any]:
    raw_bytes = get_bucket().download(QUIZ_OBJECT_PATH)
    return json.loads(raw_bytes.decode("utf-8"))


@st.cache_data(show_spinner=False, ttl=DATA_CACHE_TTL_SEC)
def list_figure_names() -> set[str]:
    items = get_bucket().list(FIGURES_PREFIX, {"limit": 1000})
    return {item["name"] for item in items if item.get("name")}


@st.cache_data(show_spinner=False, ttl=DATA_CACHE_TTL_SEC)
def resolve_figure(img_ref: str) -> bytes | None:
    # Figure bytes from <bucket>/figures/<file name>, or None if not uploaded
    img_name = Path(img_ref).name
    if img_name not in list_figure_names():
        return None
    try:
        return get_bucket().download(f"{FIGURES_PREFIX}/{img_name}")
    except Exception:
        return None


def split_text_and_images(md_text: str) -> tuple[str, list[tuple[str, str]]]:
    extracted: list[tuple[str, str]] = []

    def _collect(match: re.Match[str]) -> str:
        extracted.append((match.group(1).strip(), match.group(2).strip()))
        return ""

    cleaned = IMG_TAG_RE.sub(_collect, md_text)
    cleaned = re.sub(r"\n{3,}", "\n\n", cleaned).strip()
    return cleaned, extracted


def render_rich_markdown(md_text: str, extra_images: list[str] | None = None) -> None:
    cleaned_md, found_imgs = split_text_and_images(md_text)
    if cleaned_md:
        st.markdown(cleaned_md)

    seen_refs: set[str] = set()
    all_imgs: list[tuple[str, str]] = []
    for alt, src in found_imgs:
        if src not in seen_refs:
            seen_refs.add(src)
            all_imgs.append((alt, src))
    for src in (extra_images or []):
        if src not in seen_refs:
            seen_refs.add(src)
            all_imgs.append((Path(src).stem.replace("_", " "), src))

    for alt, src in all_imgs:
        resolved = resolve_figure(src)
        if resolved:
            st.image(resolved, caption=alt or Path(src).name, width=440)
        else:
            st.warning(f"Diagram `{Path(src).name}` not found in storage folder `{FIGURES_PREFIX}/`.")


def natural_sort_key(val: str) -> list[Any]:
    return [int(p) if p.isdigit() else p for p in re.split(r"(\d+)", str(val))]


def exam_sort_key(exam_str: str) -> tuple[int, int, str]:
    # Chronological sort key for exam sessions like 'JUNE-2026', 'JAN-2025', 'DEC-2015'
    m = re.match(r"([A-Z]+)[-\s]*(\d{4})", exam_str.upper().strip())
    if m:
        month_num = MONTH_ORDER.get(m.group(1), 0)
        year_num = int(m.group(2))
        return (year_num, month_num, exam_str)
    return (0, 0, exam_str)


def format_duration(seconds: float) -> str:
    secs = max(0, int(seconds))
    h, rem = divmod(secs, 3600)
    m, s = divmod(rem, 60)
    return f"{h:02d}:{m:02d}:{s:02d}" if h else f"{m:02d}:{s:02d}"


PASSAGE_MARKER_RE = re.compile(
    r"(?:comprehension|read\s+the\s+(?:following\s+)?passage|based\s+on\s+the\s+(?:above|following)\s+(?:passage|data|table|paragraph)|"
    r"question\s+nos?\.?\s*\d+|passage\s*[:\-(]|answer\s+the\s+(?:following\s+)?questions\s+(?:based|given))",
    re.IGNORECASE,
)
PASSAGE_RANGE_RE = re.compile(
    r"(?:q(?:uestion)?s?\s*(?:nos?\.?)?\s*|passage\s*\(\s*q?)(\d+)\s*(?:to|–|—|-)\s*q?(\d+)",
    re.IGNORECASE,
)


def _norm_prefix(text: str, n_chars: int = 90) -> str:
    cleaned = re.sub(r"\s+", " ", text or "").strip().lower()
    return cleaned[:n_chars]


def _same_context(q1: dict[str, Any], q2: dict[str, Any]) -> bool:
    return (
        q1.get("sub_unit") == q2.get("sub_unit")
        and q1.get("exam") == q2.get("exam")
    )


def shuffle_preserving_passages(questions: list[dict[str, Any]]) -> list[dict[str, Any]]:
    # Shuffle standalone questions; keep comprehension/passage sets grouped and in original order
    n = len(questions)
    if n <= 1:
        return list(questions)

    blocks: list[list[dict[str, Any]]] = []
    i = 0

    while i < n:
        q = questions[i]
        q_text = q.get("question", "")
        pref = _norm_prefix(q_text)

        # Case 1: Consecutive questions share the same passage/table prefix (>= 70 chars)
        if len(pref) >= 70:
            j = i + 1
            while j < n and _same_context(q, questions[j]) and _norm_prefix(questions[j].get("question", "")) == pref:
                j += 1
            if j - i >= 2:
                group = [dict(item, _in_passage=True) for item in questions[i:j]]
                blocks.append(group)
                i = j
                continue

        # Case 2: Explicit comprehension range in the first question (e.g., "Q73–Q77" or "Questions 107 to 111")
        if PASSAGE_MARKER_RE.search(q_text):
            rm = PASSAGE_RANGE_RE.search(q_text)
            span = 0
            if rm:
                start_n, end_n = int(rm.group(1)), int(rm.group(2))
                if 2 <= (end_n - start_n + 1) <= 10:
                    span = end_n - start_n + 1
            # Fallback: if marked as passage but no explicit range, group consecutive same-context passage items
            if span == 0:
                j = i + 1
                while j < n and _same_context(q, questions[j]) and PASSAGE_MARKER_RE.search(questions[j].get("question", "")):
                    j += 1
                if j - i >= 2:
                    group = [dict(item, _in_passage=True) for item in questions[i:j]]
                    blocks.append(group)
                    i = j
                    continue
            else:
                j = i + 1
                while j < n and (j - i) < span and _same_context(q, questions[j]):
                    j += 1
                if j - i >= 2:
                    group = [dict(item, _in_passage=True) for item in questions[i:j]]
                    blocks.append(group)
                    i = j
                    continue

        # Standalone question
        blocks.append([dict(q, _in_passage=False)])
        i += 1

    random.shuffle(blocks)
    return [item for grp in blocks for item in grp]


def render_live_header(subtitle: str, mode_label: str, start_epoch: float | None = None) -> None:
    # Compact NTA header; during an active quiz, embeds a live stopwatch from the server start time
    if start_epoch is None:
        st.markdown(
            f"""
            <div class="nta-header">
                <div>
                    <div class="nta-title">NTA UGC NET — Environmental Sciences (Paper-II)</div>
                    <div class="nta-sub">{html.escape(subtitle)}</div>
                </div>
                <div class="nta-badges">
                    <span class="nta-pill">Marking: +2 / 0</span>
                    <span class="nta-pill">{html.escape(mode_label)}</span>
                </div>
            </div>
            """,
            unsafe_allow_html=True,
        )
        return

    start_ms = int(start_epoch * 1000)
    safe_sub = html.escape(subtitle)
    safe_mode = html.escape(mode_label)
    st.iframe(
        f"""
        <html>
        <body style="margin:0;padding:0;overflow:hidden;">
        <div style="
            font-family: 'Source Sans Pro', -apple-system, BlinkMacSystemFont, sans-serif;
            background: linear-gradient(90deg, #1b365d 0%, #274c77 100%);
            color: #ffffff;
            padding: 8px 18px;
            border-radius: 8px;
            display: flex;
            justify-content: space-between;
            align-items: center;
            flex-wrap: wrap;
            gap: 8px;
            box-shadow: 0 2px 6px rgba(27, 54, 93, 0.16);
        ">
            <div>
                <div style="font-size: 1.08rem; font-weight: 700; line-height: 1.2;">
                    NTA UGC NET — Environmental Sciences (Paper-II)
                </div>
                <div style="font-size: 0.78rem; color: #dbeafe; margin-top: 1px;">
                    {safe_sub}
                </div>
            </div>
            <div style="display: flex; gap: 6px; flex-wrap: wrap; align-items: center;">
                <span style="background: rgba(255,255,255,0.16); border: 1px solid rgba(255,255,255,0.28);
                             padding: 3px 9px; border-radius: 999px; font-size: 0.78rem; font-weight: 600;">
                    +2 / 0
                </span>
                <span style="background: rgba(255,255,255,0.16); border: 1px solid rgba(255,255,255,0.28);
                             padding: 3px 9px; border-radius: 999px; font-size: 0.78rem; font-weight: 600;">
                    {safe_mode}
                </span>
                <span id="live-timer" style="background: #f59e0b; color: #0f172a;
                             padding: 3px 11px; border-radius: 999px; font-size: 0.80rem; font-weight: 700;
                             font-variant-numeric: tabular-nums;">
                    ⏱️ 00:00:00
                </span>
            </div>
        </div>
        <script>
            const startMs = {start_ms};
            const el = document.getElementById("live-timer");
            function tick() {{
                const diff = Math.max(0, Math.floor((Date.now() - startMs) / 1000));
                const h = String(Math.floor(diff / 3600)).padStart(2, "0");
                const m = String(Math.floor((diff % 3600) / 60)).padStart(2, "0");
                const s = String(diff % 60).padStart(2, "0");
                el.textContent = "⏱️ " + h + ":" + m + ":" + s;
            }}
            tick();
            setInterval(tick, 1000);
        </script>
        </body>
        </html>
        """,
        height=60,
    )


# ---------------------------------------------------------------------------
# Session State Management
# ---------------------------------------------------------------------------
def init_state() -> None:
    defaults: dict[str, Any] = {
        "auth": None,
        "logged_out": False,
        "do_logout": False,
        "session_checked_at": 0.0,
        "auth_view": "login",          # "login" | "register" | "reset"
        "pending_login": None,         # password verified, waiting for "Continue here"
        "flash": [],
        "new_pin": None,
        "username": "",
        "display_name": "",
        "stage": "setup",              # "setup" | "quiz" | "results" | "history" | admin stages
        "quiz_mode": "Practice Mode (Instant Answer & Explanation)",
        "quiz_label": "",
        "quiz_scope_type": "unit",     # "unit" | "session"
        "quiz_questions": [],
        "current_idx": 0,
        "answers": {},
        "visited": set(),
        "marked": set(),
        "clear_versions": defaultdict(int),
        "start_time": None,
        "end_time": None,
        "quiz_run_id": 0,
        "attempt_id": None,            # quiz.attempts.id of the attempt being taken
        "autosave_pending": False,     # set by clicks, saved at the start of the next run
        "start_request": None,         # quiz waiting for the archive confirmation
        "confirm_discard": None,       # attempt id waiting for discard confirmation
    }
    for k, v in defaults.items():
        if k not in st.session_state:
            st.session_state[k] = v


init_state()


# ---------------------------------------------------------------------------
# Attempt Persistence (Autosave, Resume, Discard, Submit, History)
# ---------------------------------------------------------------------------
# Every attempt write also requires this tab's session to be live (strict single session)
LIVE_SESSION = (
    "exists (select 1 from quiz.sessions s where s.user_id = %(uid)s "
    "and s.token_hash = %(th)s and s.end_reason is null)"
)

ATTEMPT_COLS = """
id::text as id, status, quiz_mode, quiz_label, scope_type, question_ids, passage_ids, answers, marked, visited,
current_idx, started_at, updated_at, submitted_at, correct_count, score, max_score
"""

OPEN_ATTEMPTS_SQL = """
select id::text as id, quiz_label, quiz_mode, jsonb_array_length(question_ids) as total,
       (select count(*) from jsonb_object_keys(answers)) as answered, updated_at
from quiz.attempts where user_id = %s and status = 'in_progress'
order by updated_at
"""

HISTORY_SQL = """
select id::text as id, quiz_label, quiz_mode, started_at, submitted_at, score, max_score, correct_count,
       jsonb_array_length(question_ids) as total, (select count(*) from jsonb_object_keys(answers)) as attempted
from quiz.attempts where user_id = %s and status = 'submitted'
order by submitted_at desc limit %s
"""


def session_params() -> dict[str, Any]:
    auth = st.session_state.auth
    return {"uid": auth["id"], "th": token_hash(auth["token"])}


def mode_short_name(mode: str) -> str:
    return "Practice" if "Practice" in mode else "Mock"


def attempt_progress() -> dict[str, Any]:
    # Only the user's answers and position; the answer key is never stored in an attempt
    return {
        "answers": Jsonb({str(k): v for k, v in st.session_state.answers.items()}),
        "marked": Jsonb(sorted(map(str, st.session_state.marked))),
        "visited": Jsonb(sorted(map(str, st.session_state.visited))),
        "idx": st.session_state.current_idx,
    }


def mark_dirty() -> None:
    st.session_state.autosave_pending = True


def handle_write_miss(msg: str) -> None:
    # A guarded write changed nothing: either this session was replaced, or the attempt is no longer open
    fresh, end_msg = load_session(st.session_state.auth["token"])
    if fresh is None:
        end_local_session(end_msg)
        st.rerun()
    st.session_state.attempt_id = None
    st.session_state.stage = "setup"
    flash("warning", msg)
    st.rerun()


def flush_autosave() -> None:
    if not st.session_state.autosave_pending:
        return
    st.session_state.autosave_pending = False
    if not st.session_state.attempt_id:
        return
    try:
        changed = db_exec(
            f"""update quiz.attempts set answers = %(answers)s, marked = %(marked)s, visited = %(visited)s,
                  current_idx = %(idx)s
                where id = %(aid)s::uuid and user_id = %(uid)s and status = 'in_progress' and {LIVE_SESSION}""",
            {**attempt_progress(), **session_params(), "aid": st.session_state.attempt_id},
        )
    except Exception:
        st.session_state.autosave_pending = True
        st.toast("Autosave failed. Your answers are kept in this tab and will be saved on your next click.")
        return
    if changed == 0:
        handle_write_miss("This attempt is no longer open (it was archived or submitted).")


def load_open_attempts() -> list[dict[str, Any]]:
    return db_all(OPEN_ATTEMPTS_SQL, (st.session_state.auth["id"],))


def create_attempt(shuffled_qs: list[dict[str, Any]], mode: str, label: str, scope_type: str,
                   archive_id: str | None) -> tuple[str, float]:
    params = {
        **session_params(), **attempt_progress(), "mode": mode, "label": label, "scope": scope_type,
        "qids": Jsonb([str(q["id"]) for q in shuffled_qs]),
        "pids": Jsonb([str(q["id"]) for q in shuffled_qs if q.get("_in_passage")]),
        "archive_id": archive_id,
    }
    with get_pool().connection() as conn:
        conn.execute("select id from quiz.users where id = %(uid)s for update", params)  # serialises starts per user
        if not conn.execute(f"select {LIVE_SESSION} as ok", params).fetchone()["ok"]:
            raise SessionLost()
        if archive_id:
            conn.execute("update quiz.attempts set status = 'archived' "
                         "where id = %(archive_id)s::uuid and user_id = %(uid)s and status = 'in_progress'", params)
        saved = conn.execute(
            """insert into quiz.attempts (user_id, quiz_mode, quiz_label, scope_type, question_ids, passage_ids,
                                          answers, marked, visited, current_idx)
               values (%(uid)s, %(mode)s, %(label)s, %(scope)s, %(qids)s, %(pids)s,
                       %(answers)s, %(marked)s, %(visited)s, %(idx)s)
               returning id::text as id, started_at""",
            params,
        ).fetchone()
    return saved["id"], saved["started_at"].timestamp()


def restore_attempt(row: dict[str, Any], questions_by_id: dict[str, dict[str, Any]], for_review: bool = False) -> bool:
    # Rebuild the same shuffled order from saved ids (ids missing from the bank are skipped)
    passage_ids = set(row.get("passage_ids") or [])
    qs = [
        dict(questions_by_id[qid], _in_passage=(qid in passage_ids))
        for qid in row.get("question_ids") or []
        if qid in questions_by_id
    ]
    if not qs:
        return False
    id_lookup = {str(q["id"]): q["id"] for q in qs}
    st.session_state.quiz_questions = qs
    st.session_state.quiz_mode = row["quiz_mode"]
    st.session_state.quiz_label = row["quiz_label"]
    st.session_state.quiz_scope_type = row["scope_type"]
    st.session_state.answers = {id_lookup[k]: v for k, v in (row.get("answers") or {}).items() if k in id_lookup}
    st.session_state.marked = {id_lookup[k] for k in map(str, row.get("marked") or []) if k in id_lookup}
    st.session_state.visited = {id_lookup[k] for k in map(str, row.get("visited") or []) if k in id_lookup}
    st.session_state.current_idx = min(max(int(row.get("current_idx") or 0), 0), len(qs) - 1)
    st.session_state.clear_versions = defaultdict(int)
    st.session_state.start_time = row["started_at"].timestamp()
    st.session_state.quiz_run_id += 1
    st.session_state.autosave_pending = False
    if for_review:
        st.session_state.end_time = (row["submitted_at"] or datetime.now(timezone.utc)).timestamp()
        st.session_state.attempt_id = None
        st.session_state.stage = "results"
    else:
        st.session_state.end_time = None
        st.session_state.attempt_id = row["id"]
        st.session_state.stage = "quiz"
    return True


def resume_attempt(attempt_id: str, questions_by_id: dict[str, dict[str, Any]]) -> None:
    row = db_one(f"select {ATTEMPT_COLS} from quiz.attempts "
                 "where id = %s::uuid and user_id = %s and status = 'in_progress'",
                 (attempt_id, st.session_state.auth["id"]))
    if not row or not restore_attempt(row, questions_by_id):
        flash("warning", "This attempt could not be resumed (it is no longer open or its questions were removed).")


def open_history_attempt(attempt_id: str, questions_by_id: dict[str, dict[str, Any]]) -> None:
    row = db_one(f"select {ATTEMPT_COLS} from quiz.attempts "
                 "where id = %s::uuid and user_id = %s and status = 'submitted'",
                 (attempt_id, st.session_state.auth["id"]))
    if not row or not restore_attempt(row, questions_by_id, for_review=True):
        flash("warning", "This attempt could not be opened (its questions are no longer in the question bank).")


def discard_attempt(attempt_id: str) -> None:
    changed = db_exec(
        f"""update quiz.attempts set status = 'archived'
            where id = %(aid)s::uuid and user_id = %(uid)s and status = 'in_progress' and {LIVE_SESSION}""",
        {**session_params(), "aid": attempt_id},
    )
    st.session_state.confirm_discard = None
    if attempt_id == st.session_state.attempt_id:
        reset_quiz_state()
    if changed == 0:
        handle_write_miss("This attempt was already closed.")
    flash("success", "Attempt discarded (archived).")


def submit_attempt() -> bool:
    # Score is computed here on the Streamlit server; the database trigger locks the row afterwards
    qs = st.session_state.quiz_questions
    correct_n = sum(1 for q in qs if st.session_state.answers.get(q["id"]) == q.get("answer"))
    try:
        changed = db_exec(
            f"""update quiz.attempts set status = 'submitted', answers = %(answers)s, marked = %(marked)s,
                  visited = %(visited)s, current_idx = %(idx)s, correct_count = %(correct)s,
                  score = %(score)s, max_score = %(max_score)s
                where id = %(aid)s::uuid and user_id = %(uid)s and status = 'in_progress' and {LIVE_SESSION}""",
            {**attempt_progress(), **session_params(), "aid": st.session_state.attempt_id,
             "correct": correct_n, "score": correct_n * 2, "max_score": len(qs) * 2},
        )
    except Exception:
        st.toast("Could not submit to the server. Check the network and click Finish again.")
        return False
    if changed == 0:
        handle_write_miss("This attempt was already closed, so it was not submitted.")
    st.session_state.attempt_id = None
    st.session_state.autosave_pending = False
    return True


def reset_quiz_state() -> None:
    st.session_state.attempt_id = None
    st.session_state.autosave_pending = False
    st.session_state.quiz_questions = []
    st.session_state.answers = {}
    st.session_state.visited = set()
    st.session_state.marked = set()
    st.session_state.current_idx = 0
    st.session_state.start_time = None
    st.session_state.end_time = None
    st.session_state.stage = "setup"


def render_open_attempts(open_attempts: list[dict[str, Any]], questions_by_id: dict[str, dict[str, Any]]) -> None:
    with st.container(border=True):
        st.markdown(f"**Unfinished attempts ({len(open_attempts)}/{MAX_OPEN_ATTEMPTS})**")
        for att in reversed(open_attempts):
            c1, c2, c3 = st.columns([4.2, 1, 1], vertical_alignment="center")
            c1.markdown(
                f"{html.escape(att['quiz_label'])} | {mode_short_name(att['quiz_mode'])} | "
                f"{att['answered']}/{att['total']} answered | saved {att['updated_at'].astimezone(IST):%d %b %H:%M}"
            )
            if c2.button("Resume", key=f"resume_{att['id']}", type="primary", width="stretch"):
                resume_attempt(att["id"], questions_by_id)
                st.rerun()
            if c3.button("Discard", key=f"discard_{att['id']}", width="stretch"):
                st.session_state.confirm_discard = att["id"]
                st.rerun()
            if st.session_state.confirm_discard == att["id"]:
                st.warning(f"Discard '{att['quiz_label']}'? It will be archived and cannot be resumed.")
                d1, d2 = st.columns(2)
                if d1.button("Yes, discard", key=f"discard_yes_{att['id']}", type="primary", width="stretch"):
                    discard_attempt(att["id"])
                    st.rerun()
                if d2.button("Cancel", key=f"discard_no_{att['id']}", width="stretch"):
                    st.session_state.confirm_discard = None
                    st.rerun()


def request_start(selected_questions: list[dict[str, Any]], mode: str, label: str, scope_type: str) -> None:
    st.session_state.start_request = {"qs": selected_questions, "mode": mode, "label": label,
                                      "scope": scope_type, "confirmed": False}


def handle_start_request() -> None:
    # Starts a requested quiz; asks first when an unfinished attempt must be archived to make room
    req = st.session_state.start_request
    if not req:
        return
    open_attempts = load_open_attempts()
    same = next((a for a in open_attempts if a["quiz_label"] == req["label"]), None)
    victim = same or (open_attempts[0] if len(open_attempts) >= MAX_OPEN_ATTEMPTS else None)
    if victim is None or req["confirmed"]:
        st.session_state.start_request = None
        start_quiz(req["qs"], req["mode"], req["label"], req["scope"], victim["id"] if victim else None)
        st.rerun()
    with st.container(border=True):
        reason = ("You already have an unfinished attempt with the same name" if same
                  else f"You already have {MAX_OPEN_ATTEMPTS} unfinished attempts (the maximum)")
        st.warning(
            f"{reason}. Starting '{req['label']}' will archive your "
            f"{'' if same else 'oldest '}unfinished attempt: '{victim['quiz_label']}' "
            f"({victim['answered']}/{victim['total']} answered, last saved "
            f"{victim['updated_at'].astimezone(IST):%d %b %H:%M} IST). Archived attempts cannot be resumed."
        )
        c1, c2 = st.columns(2)
        if c1.button("Archive it and start", type="primary", width="stretch"):
            req["confirmed"] = True
            st.rerun()
        if c2.button("Cancel", width="stretch"):
            st.session_state.start_request = None
            st.rerun()
    st.stop()


def render_history_page(questions_by_id: dict[str, dict[str, Any]]) -> None:
    st.markdown("#### My Attempts (Submitted)")
    rows = db_all(HISTORY_SQL, (st.session_state.auth["id"], HISTORY_LIMIT))
    if not rows:
        st.info("No submitted attempts yet.")
        return
    table = []
    for r in rows:
        acc = f"{r['correct_count'] / r['attempted'] * 100:.1f}%" if r["attempted"] else "–"
        table.append({
            "Submitted (IST)": r["submitted_at"].astimezone(IST).strftime("%Y-%m-%d %H:%M"),
            "Quiz": r["quiz_label"],
            "Mode": mode_short_name(r["quiz_mode"]),
            "Score": f"{r['score']} / {r['max_score']}",
            "Attempted": f"{r['attempted']} / {r['total']}",
            "Accuracy": acc,
            "Time Taken": format_duration((r["submitted_at"] - r["started_at"]).total_seconds()),
        })
    event = st.dataframe(table, hide_index=True, width="stretch", on_select="rerun",
                         selection_mode="single-row", key="history_tbl")
    picked = event.selection.rows
    st.caption("Select a row, then open its full answer review.")
    if st.button("Open Review", type="primary", disabled=not picked):
        open_history_attempt(rows[picked[0]]["id"], questions_by_id)
        st.rerun()


# ---------------------------------------------------------------------------
# Admin: Users (approve, manage, add). Admins manage only "user" accounts.
# ---------------------------------------------------------------------------
USERS_SQL = """
select u.id, u.username, u.display_name, u.role, u.status, u.expires_at, u.locked_until, u.created_at,
       u.last_login_at,
       exists (select 1 from quiz.sessions s where s.user_id = u.id and s.end_reason is null) as online
from quiz.users u
order by (u.status = 'pending') desc, u.role, u.username
"""


def require_admin() -> None:
    # Re-check the role in the database, not only the value cached in this tab
    row = db_one("select role from quiz.users where id = %s and status = 'active'", (st.session_state.auth["id"],))
    if not row or row["role"] != "admin":
        st.error("Admin access required.")
        st.stop()


def user_action(user_id: int, sql: str, params: tuple, done_msg: str, allow_zero: bool = False) -> bool:
    target = db_one("select id, username, role from quiz.users where id = %s", (user_id,))
    if target is None or target["role"] != "user" or target["id"] == st.session_state.auth["id"]:
        flash("error", "You are not allowed to change this account.")
        return False
    try:
        changed = db_exec(sql, params)
    except psycopg.Error as err:
        flash("error", f"Not changed: {err.diag.message_primary or err}")
        return False
    if not changed and not allow_zero:
        flash("warning", "Nothing changed: the account was already updated.")
        return False
    flash("success", done_msg.format(username=target["username"]))
    return True


def end_user_sessions(user_id: int, reason: str) -> None:
    db_exec("update quiz.sessions set end_reason = %s, ended_at = now() where user_id = %s and end_reason is null",
            (reason, user_id))


def account_status_text(u: dict[str, Any]) -> str:
    now = datetime.now(timezone.utc)
    if u["status"] != "active":
        return u["status"].title()
    if u["role"] != "admin" and u["expires_at"] <= now:
        return "Expired"
    if u["locked_until"] and u["locked_until"] > now:
        return "Locked"
    return "Active"


def render_user_actions(u: dict[str, Any]) -> None:
    uid = u["id"]
    st.caption(f"{u['username']} | {u['display_name']} | {account_status_text(u)} | "
               f"expires {u['expires_at'].astimezone(IST):%d %b %Y} | {'logged in' if u['online'] else 'not logged in'}")
    c1, c2, c3, c4 = st.columns(4)
    if u["status"] == "active":
        if c1.button("Deactivate", key="act_off", width="stretch"):
            if user_action(uid, "update quiz.users set status = 'inactive' where id = %s", (uid,),
                           "{username} deactivated."):
                end_user_sessions(uid, "admin")
            st.rerun()
    elif c1.button("Activate", key="act_on", width="stretch"):
        user_action(uid, "update quiz.users set status = 'active' where id = %s", (uid,), "{username} activated.")
        st.rerun()
    if c2.button("Force logout", key="act_logout", width="stretch"):
        user_action(uid, "update quiz.sessions set end_reason = 'admin', ended_at = now() "
                         "where user_id = %s and end_reason is null", (uid,),
                    "{username} logged out.", allow_zero=True)
        st.rerun()
    if c3.button("Unlock", key="act_unlock", width="stretch"):
        user_action(uid, "update quiz.users set failed_logins = 0, locked_until = null where id = %s", (uid,),
                    "{username} unlocked.")
        st.rerun()
    if c4.button("Generate reset PIN", key="act_pin", width="stretch"):
        pin = f"{secrets.randbelow(10 ** RESET_PIN_DIGITS):0{RESET_PIN_DIGITS}d}"
        until = datetime.now(IST) + timedelta(hours=RESET_PIN_HOURS)
        if user_action(uid, """update quiz.users set reset_pin_hash = crypt(%s, gen_salt('bf', 10)),
                                 reset_pin_expires = now() + make_interval(hours => %s) where id = %s""",
                       (pin, RESET_PIN_HOURS, uid), "Reset PIN created for {username}."):
            st.session_state.new_pin = (u["username"], pin, until)
        st.rerun()


def render_admin_users_page() -> None:
    require_admin()
    show_flash()
    if st.session_state.new_pin:
        username, pin, until = st.session_state.new_pin
        st.success(f"Reset PIN for {username}: {pin}  (valid until {until:%H:%M} IST, single use). "
                   "Share it with the user now; it is not shown again.")
        st.session_state.new_pin = None
    users = db_all(USERS_SQL)
    pending = [u for u in users if u["status"] == "pending"]

    with st.container(border=True):
        st.markdown(f"**Pending registrations ({len(pending)})**")
        if not pending:
            st.caption("No registrations waiting.")
        for u in pending:
            c1, c2, c3 = st.columns([4, 1, 1], vertical_alignment="center")
            c1.text(f"{u['username']}  |  {u['display_name']}  |  registered "
                    f"{u['created_at'].astimezone(IST):%Y-%m-%d %H:%M} IST")
            if c2.button("Approve", key=f"ok_{u['id']}", type="primary", width="stretch"):
                user_action(u["id"], """update quiz.users set status = 'active', approved_at = now(), approved_by = %s
                                        where id = %s and status = 'pending'""",
                            (st.session_state.auth["id"], u["id"]), "{username} approved.")
                st.rerun()
            if c3.button("Reject", key=f"rej_{u['id']}", width="stretch"):
                user_action(u["id"], "delete from quiz.users where id = %s and status = 'pending'", (u["id"],),
                            "Registration of {username} removed.")
                st.rerun()

    with st.container(border=True):
        st.markdown("**All users**")
        st.dataframe([{
            "Username": u["username"], "Name": u["display_name"], "Role": u["role"].title(),
            "Status": account_status_text(u),
            "Expires (IST)": "" if u["role"] == "admin" else u["expires_at"].astimezone(IST).strftime("%Y-%m-%d"),
            "Logged in": u["online"],
            "Last login (IST)": u["last_login_at"].astimezone(IST).strftime("%Y-%m-%d %H:%M") if u["last_login_at"] else "",
        } for u in users if u["status"] != "pending"], hide_index=True, width="stretch")

    manageable = [u for u in users if u["status"] != "pending" and u["role"] == "user"]
    with st.container(border=True):
        st.markdown("**Manage a user**")
        if not manageable:
            st.caption("No user accounts to manage.")
        else:
            by_id = {u["id"]: u for u in manageable}
            uid = st.selectbox("User", list(by_id), key="mgr_user",
                               format_func=lambda i: f"{by_id[i]['username']} ({account_status_text(by_id[i])})")
            render_user_actions(by_id[uid])

    with st.container(border=True):
        st.markdown("**Add a user** (active immediately, default expiry)")
        with st.form("add_user_form", clear_on_submit=True):
            c1, c2, c3 = st.columns(3)
            new_username = c1.text_input("Username")
            new_name = c2.text_input("Full name")
            new_pwd = c3.text_input(f"Initial password (min {MIN_PASSWORD_LEN})", type="password")
            added = st.form_submit_button("Add user", type="primary")
        if added:
            new_username = normalize_username(new_username)
            name = clean_display_name(new_name)
            error = validate_new_account(new_username, new_pwd, new_pwd) or (None if name else "Enter the full name.")
            if error:
                st.error(error)
            else:
                try:
                    db_exec("""insert into quiz.users (username, password_hash, display_name, role, status,
                                                       approved_at, approved_by)
                               values (%s, crypt(%s, gen_salt('bf', 10)), %s, 'user', 'active', now(), %s)""",
                            (new_username, new_pwd, name, st.session_state.auth["id"]))
                    flash("success", f"{new_username} added.")
                    st.rerun()
                except psycopg.errors.UniqueViolation:
                    st.error("That username is already in use.")


# ---------------------------------------------------------------------------
# Quiz Lifecycle
# ---------------------------------------------------------------------------
def start_quiz(
    selected_questions: list[dict[str, Any]],
    mode: str,
    label: str,
    scope_type: str,
    archive_id: str | None = None,
) -> bool:
    shuffled_qs = shuffle_preserving_passages(selected_questions)
    st.session_state.quiz_questions = shuffled_qs
    st.session_state.quiz_mode = mode
    st.session_state.quiz_label = label
    st.session_state.quiz_scope_type = scope_type
    st.session_state.current_idx = 0
    st.session_state.answers = {}
    st.session_state.visited = {shuffled_qs[0]["id"]} if shuffled_qs else set()
    st.session_state.marked = set()
    st.session_state.clear_versions = defaultdict(int)
    st.session_state.end_time = None
    st.session_state.quiz_run_id += 1
    st.session_state.autosave_pending = False
    try:
        attempt_id, started_epoch = create_attempt(shuffled_qs, mode, label, scope_type, archive_id)
    except SessionLost:
        st.session_state.session_checked_at = 0.0  # next run re-checks and shows why
        reset_quiz_state()
        return False
    except (psycopg.errors.UniqueViolation, psycopg.errors.RaiseException):
        reset_quiz_state()
        flash("warning", "Your unfinished attempts changed in the meantime. Please try again.")
        return False
    except NETWORK_ERRORS:
        reset_quiz_state()
        flash("error", "Cannot reach the database, so the quiz was not started. Please try again.")
        return False
    st.session_state.attempt_id = attempt_id
    st.session_state.start_time = started_epoch
    st.session_state.stage = "quiz"
    return True


def go_to_question(idx: int) -> None:
    qs = st.session_state.quiz_questions
    if 0 <= idx < len(qs):
        st.session_state.current_idx = idx
        st.session_state.visited.add(qs[idx]["id"])
        mark_dirty()


def finish_quiz() -> None:
    if st.session_state.attempt_id and not submit_attempt():
        return
    st.session_state.end_time = time.time()
    st.session_state.stage = "results"


def get_question_status(qid: str) -> str:
    is_ans = qid in st.session_state.answers
    is_rev = qid in st.session_state.marked
    is_vis = qid in st.session_state.visited
    if is_ans and is_rev:
        return "ans_rev"
    if is_ans:
        return "answered"
    if is_rev:
        return "marked"
    if is_vis:
        return "not_answered"
    return "not_visited"


def status_emoji(status: str) -> str:
    return {
        "answered": "🟢",
        "not_answered": "🔴",
        "marked": "🟣",
        "ans_rev": "🔵",
        "not_visited": "⚪",
    }[status]

# ---------------------------------------------------------------------------
# Gatekeeper: Login, Session Re-check, Autosave Flush, Logout
# ---------------------------------------------------------------------------
auth = login_gate()
st.session_state.username = auth["username"]
st.session_state.display_name = auth["display_name"] or auth["username"]
is_admin = auth["role"] == "admin"
flush_autosave()
run_logout(auth)

# ---------------------------------------------------------------------------
# Load Question Bank from Private Supabase Storage (Locked — No User Upload)
# ---------------------------------------------------------------------------
try:
    quiz_data = load_quiz_bank()
except Exception:
    st.error("Could not load the question bank from storage. Please contact the administrator.")
    st.stop()
all_questions: list[dict[str, Any]] = quiz_data.get("questions", [])
questions_by_id = {str(q["id"]): q for q in all_questions}

if st.session_state.stage in ("quiz", "results") and not st.session_state.quiz_questions:
    st.session_state.stage = "setup"

# ---------------------------------------------------------------------------
# Sidebar: Candidate Info & Quick Controls
# ---------------------------------------------------------------------------
with st.sidebar:
    st.markdown(f"### 👤 {st.session_state.display_name}")
    st.caption(f"Signed in as `{st.session_state.username}`")
    if not is_admin:
        st.caption(f"Access valid until {auth['expires_at'].astimezone(IST):%d %b %Y}")
    st.info(f"Question Bank: **{len(all_questions)}** PYQs (Units 1–10)")
    if st.button("My Attempts (History)", width="stretch"):
        st.session_state.stage = "history"
        st.rerun()

    if st.session_state.stage != "setup":
        st.divider()
        if st.button("🏠 Change Unit / Exam Session", width="stretch"):
            st.session_state.stage = "setup"
            st.rerun()
        if st.session_state.stage == "quiz":
            if st.button("🏁 Finish & View Score", type="primary", width="stretch"):
                finish_quiz()
                st.rerun()

    if is_admin:
        st.divider()
        if st.button("🖼️ Admin: Verify Diagrams", width="stretch"):
            st.session_state.stage = "verify_diagrams"
            st.rerun()
        if st.button("Admin: Manage Users", width="stretch"):
            st.session_state.stage = "admin_users"
            st.rerun()

    st.divider()
    st.button("🚪 Logout", key="sidebar_logout_btn", on_click=request_logout, width="stretch")

# ---------------------------------------------------------------------------
# Top-Right User & Logout Bar (Always Visible)
# ---------------------------------------------------------------------------
nav_items = [("My Attempts", "history")]
if is_admin:
    nav_items += [("Manage Users", "admin_users"), ("Verify Diagrams", "verify_diagrams")]
top_cols = st.columns([4.0] + [1.3] * (len(nav_items) + 1) + [1.1], vertical_alignment="center")
top_cols[0].caption(f"👤 Logged in as **{st.session_state.display_name}** (`{st.session_state.username}`)")
with top_cols[1]:
    if st.session_state.stage != "setup":
        if st.button("🏠 New Quiz", key="top_home_btn", width="stretch"):
            st.session_state.stage = "setup"
            st.rerun()
for nav_col, (nav_label, nav_stage) in zip(top_cols[2:-1], nav_items):
    if nav_col.button(nav_label, key=f"top_nav_{nav_stage}", width="stretch",
                      type="primary" if st.session_state.stage == nav_stage else "secondary"):
        st.session_state.stage = nav_stage
        st.rerun()
with top_cols[-1]:
    st.button("🚪 Logout", key="top_logout_btn", on_click=request_logout, width="stretch")

# ---------------------------------------------------------------------------
# Header Banner
# ---------------------------------------------------------------------------
mode_short = (
    "Practice Mode"
    if "Practice" in st.session_state.quiz_mode
    else "NTA CBT Mock Mode"
)

if st.session_state.stage == "quiz":
    render_live_header(
        subtitle=st.session_state.quiz_label,
        mode_label=mode_short,
        start_epoch=st.session_state.start_time,
    )
elif st.session_state.stage == "results":
    render_live_header(
        subtitle=f"Completed: {st.session_state.quiz_label}",
        mode_label=mode_short,
    )
else:
    render_live_header(
        subtitle="Select Unit-wise or Year-wise (Exam Session) to begin",
        mode_label="Untimed CBT",
    )

show_flash()
handle_start_request()

# ---------------------------------------------------------------------------
# STAGE 1: SETUP SCREEN (Unit-wise OR Year-wise Exam Session)
# ---------------------------------------------------------------------------
if st.session_state.stage == "setup":
    # Unfinished attempts (up to MAX_OPEN_ATTEMPTS): resume or discard
    try:
        open_attempts = load_open_attempts()
    except NETWORK_ERRORS:
        open_attempts = []
        st.error("Cannot reach the database to load your unfinished attempts. Please refresh.")
    if open_attempts:
        render_open_attempts(open_attempts, questions_by_id)

    col1, col2 = st.columns([1.4, 1.0], gap="large")

    with col1:
        selection_type = st.radio(
            "1. Choose Practice Track",
            options=["Unit-wise (Units 1 to 10)", "Year-wise (Exam Session)"],
            horizontal=True,
        )

        if selection_type.startswith("Unit-wise"):
            scope_type = "unit"
            chapters = sorted(
                {q.get("chapter") for q in all_questions if q.get("chapter") in range(1, 11)}
            )
            chapter_titles: dict[int, str] = {}
            chapter_counts: dict[int, int] = defaultdict(int)
            for q in all_questions:
                ch = q.get("chapter")
                if ch in range(1, 11):
                    chapter_counts[ch] += 1
                    if ch not in chapter_titles:
                        chapter_titles[ch] = q.get("chapter_title") or f"Unit {ch}"

            selected_chapter = st.selectbox(
                "2. Select Unit (One Unit at a Time)",
                options=chapters,
                format_func=lambda c: f"Unit {c}: {chapter_titles[c]}  ({chapter_counts[c]} Qs)",
            )
            filtered_qs = [q for q in all_questions if q.get("chapter") == selected_chapter]
            quiz_label = f"Unit {selected_chapter}: {chapter_titles[selected_chapter]}"
        else:
            scope_type = "session"
            session_counts: dict[str, int] = defaultdict(int)
            for q in all_questions:
                ex = q.get("exam", "").strip()
                if ex:
                    session_counts[ex] += 1

            available_sessions = sorted(
                session_counts.keys(),
                key=exam_sort_key,
                reverse=True,
            )
            selected_session = st.selectbox(
                "2. Select Exam Session",
                options=available_sessions,
                format_func=lambda s: f"{s}  ({session_counts[s]} Qs)",
            )
            filtered_qs = [q for q in all_questions if q.get("exam", "").strip() == selected_session]
            quiz_label = f"Exam Session: {selected_session}"

    with col2:
        quiz_mode = st.radio(
            "3. Select Quiz Mode",
            options=[
                "Practice Mode (Instant Answer & Explanation)",
                "NTA CBT Mock Mode (Check Answers on Finish)",
            ],
            index=0,
            help=(
                "Practice Mode shows the correct answer and explanation immediately. "
                "Mock Mode reveals your score and explanations only after clicking Finish."
            ),
        )
        st.caption("🔀 Questions are automatically shuffled every attempt (comprehension passage sets stay in order).")

    st.divider()
    total_avail = len(filtered_qs)
    m1, m2, m3 = st.columns(3)
    m1.metric("Questions Loaded", total_avail)
    m2.metric("Maximum Marks", total_avail * 2)
    m3.metric("Time Limit", "Untimed (Live Timer)")

    # One unfinished attempt per unit / exam session: offer to resume it instead of starting again
    existing = next((a for a in open_attempts if a["quiz_label"] == quiz_label), None)
    if existing:
        st.info(
            f"You have an unfinished attempt for {quiz_label} ({existing['answered']}/{existing['total']} answered, "
            f"{mode_short_name(existing['quiz_mode'])} mode). Resume it, or discard it above to start fresh."
        )
        if st.button("▶️ Resume This Attempt", type="primary", width="stretch"):
            resume_attempt(existing["id"], questions_by_id)
            st.rerun()
    elif st.button(
        f"🚀 Start Quiz ({total_avail} Questions)",
        type="primary",
        disabled=(total_avail == 0),
        width="stretch",
    ):
        request_start(filtered_qs, quiz_mode, quiz_label, scope_type)
        st.rerun()


# ---------------------------------------------------------------------------
# STAGE 2: ACTIVE CBT QUIZ INTERFACE
# ---------------------------------------------------------------------------
elif st.session_state.stage == "quiz":
    qs = st.session_state.quiz_questions
    total_q = len(qs)
    idx = st.session_state.current_idx
    q = qs[idx]
    qid = q["id"]
    st.session_state.visited.add(qid)
    is_practice = "Practice" in st.session_state.quiz_mode

    left_col, right_col = st.columns([3.2, 1.25], gap="medium")

    # ---------------- LEFT COLUMN: QUESTION & OPTIONS ----------------
    with left_col:
        is_marked = qid in st.session_state.marked
        review_badge = '<span class="meta-tag tag-review">🔖 Marked</span>' if is_marked else ""
        passage_badge = '<span class="meta-tag tag-passage">📄 Passage Set</span>' if q.get("_in_passage") else ""
        tags_html = (
            f'<span class="meta-tag tag-unit">Unit {q.get("sub_unit", "-")}</span>'
            f'<span class="meta-tag tag-exam">{q.get("exam", "PYQ")}</span>'
            f'<span class="meta-tag tag-marks">+2</span>'
            f'{passage_badge}{review_badge}'
        )
        st.markdown(
            f'<div class="q-meta-bar">'
            f'<div class="q-num-label">Question {idx + 1} of {total_q} '
            f'<span style="color:#64748b;font-weight:500;font-size:0.82rem;">({qid})</span></div>'
            f'<div>{tags_html}</div>'
            f'</div>',
            unsafe_allow_html=True,
        )

        with st.container(border=True):
            q_imgs_only = [
                img for img in q.get("images", [])
                if img not in q.get("explanation", "")
            ]
            render_rich_markdown(q.get("question", ""), extra_images=q_imgs_only)

        options_dict: dict[str, str] = q.get("options", {})
        option_letters = [k for k in ("A", "B", "C", "D") if k in options_dict]

        current_saved = st.session_state.answers.get(qid)
        default_index = option_letters.index(current_saved) if current_saved in option_letters else None

        clear_ver = st.session_state.clear_versions[qid]
        radio_key = f"radio_{st.session_state.quiz_run_id}_{qid}_{clear_ver}"

        def _on_select(question_id: str = qid, r_key: str = radio_key) -> None:
            val = st.session_state.get(r_key)
            if val in ("A", "B", "C", "D"):
                st.session_state.answers[question_id] = val
                mark_dirty()

        selected_opt = st.radio(
            "Select your answer:",
            options=option_letters,
            index=default_index,
            key=radio_key,
            on_change=_on_select,
            label_visibility="collapsed",
            format_func=lambda letter: f"**({letter})** &nbsp; {options_dict.get(letter, '')}",
        )

        if selected_opt in ("A", "B", "C", "D"):
            st.session_state.answers[qid] = selected_opt

        # Bottom Navigation Bar (kept above explanation so Next is always reachable without scrolling)
        user_choice = st.session_state.answers.get(qid)
        b1, b2, b3, b4, b5 = st.columns([1.0, 1.45, 1.0, 1.0, 1.05])

        with b1:
            if st.button("⬅️ Prev", disabled=(idx == 0), width="stretch"):
                go_to_question(idx - 1)
                st.rerun()

        with b2:
            mark_label = "🔖 Unmark" if is_marked else "🔖 Mark & Next"
            if st.button(mark_label, width="stretch"):
                if is_marked:
                    st.session_state.marked.discard(qid)
                else:
                    st.session_state.marked.add(qid)
                if idx + 1 < total_q:
                    go_to_question(idx + 1)
                mark_dirty()
                st.rerun()

        with b3:
            if st.button("🧹 Clear", disabled=(user_choice is None), width="stretch"):
                st.session_state.answers.pop(qid, None)
                st.session_state.clear_versions[qid] += 1
                mark_dirty()
                st.rerun()

        with b4:
            if st.button(
                "Next ➡️",
                type="primary" if idx + 1 < total_q else "secondary",
                disabled=(idx + 1 >= total_q),
                width="stretch",
            ):
                go_to_question(idx + 1)
                st.rerun()

        with b5:
            if st.button(
                "🏁 Finish",
                type="primary" if idx + 1 == total_q else "secondary",
                width="stretch",
            ):
                finish_quiz()
                st.rerun()

        # Practice Mode Instant Feedback & Explanation
        correct_ans = q.get("answer", "")
        if is_practice and user_choice:
            if user_choice == correct_ans:
                st.markdown(
                    f'<div class="fb-correct">✅ Correct! &nbsp; Your Answer: ({user_choice}) &nbsp;|&nbsp; +2 Marks</div>',
                    unsafe_allow_html=True,
                )
            else:
                correct_text = options_dict.get(correct_ans, "")
                st.markdown(
                    f'<div class="fb-wrong">❌ Incorrect! &nbsp; Selected: ({user_choice}) &nbsp;|&nbsp; '
                    f'Correct: ({correct_ans}) — {html.escape(correct_text)}</div>',
                    unsafe_allow_html=True,
                )

            with st.container(border=True):
                st.markdown('<div class="exp-title">📘 Explanation</div>', unsafe_allow_html=True)
                if q.get("answer_note"):
                    st.caption(f"Answer Key Note: {q['answer_note']}")
                render_rich_markdown(q.get("explanation", "No explanation available."))

    # ---------------- RIGHT COLUMN: COMPACT QUESTION PALETTE ----------------
    with right_col:
        st.markdown("**🗂️ Question Palette**")

        status_counts: dict[str, int] = defaultdict(int)
        for item in qs:
            status_counts[get_question_status(item["id"])] += 1

        st.markdown(
            f"""
            <div class="legend-grid">
                <div class="legend-item"><span class="dot dot-ans"></span>Ans: <b>{status_counts['answered']}</b></div>
                <div class="legend-item"><span class="dot dot-notans"></span>Not Ans: <b>{status_counts['not_answered']}</b></div>
                <div class="legend-item"><span class="dot dot-rev"></span>Marked: <b>{status_counts['marked']}</b></div>
                <div class="legend-item"><span class="dot dot-ansrev"></span>A+M: <b>{status_counts['ans_rev']}</b></div>
                <div class="legend-item" style="grid-column: span 2;"><span class="dot dot-unvis"></span>Not Visited: <b>{status_counts['not_visited']}</b></div>
            </div>
            """,
            unsafe_allow_html=True,
        )

        if is_practice:
            attempted_n = len(st.session_state.answers)
            correct_n = sum(
                1 for item in qs
                if st.session_state.answers.get(item["id"]) == item.get("answer")
            )
            acc = (correct_n / attempted_n * 100.0) if attempted_n else 0.0
            s1, s2 = st.columns(2)
            s1.metric("Score", f"{correct_n * 2}/{attempted_n * 2}")
            s2.metric("Accuracy", f"{acc:.0f}%")

        # Quick Jump
        jump_col1, jump_col2 = st.columns([2, 1])
        with jump_col1:
            jump_num = st.number_input(
                "Jump to Q#",
                min_value=1,
                max_value=total_q,
                value=idx + 1,
                step=1,
                label_visibility="collapsed",
            )
        with jump_col2:
            if st.button("Go", width="stretch"):
                go_to_question(int(jump_num) - 1)
                st.rerun()

        # Show all questions together in one scrollable box (no grouping)
        cols_per_row = 5
        with st.container(height=340, border=True):
            for row_start in range(0, total_q, cols_per_row):
                btn_cols = st.columns(cols_per_row)
                for offset in range(cols_per_row):
                    q_index = row_start + offset
                    if q_index >= total_q:
                        break
                    item = qs[q_index]
                    st_code = get_question_status(item["id"])
                    icon = status_emoji(st_code)
                    is_current = q_index == idx
                    with btn_cols[offset]:
                        if st.button(
                            f"{icon}{q_index + 1}",
                            key=f"pal_{st.session_state.quiz_run_id}_{q_index}",
                            type="primary" if is_current else "secondary",
                            width="stretch",
                            help=f"{item['id']} ({item.get('exam', '')}) — {st_code.replace('_', ' ').title()}",
                        ):
                            go_to_question(q_index)
                            st.rerun()


# ---------------------------------------------------------------------------
# ADMIN STAGE: FULL-PAGE DIAGRAM QUESTION VERIFICATION
# ---------------------------------------------------------------------------
elif st.session_state.stage == "history":
    render_history_page(questions_by_id)

elif st.session_state.stage == "admin_users":
    render_admin_users_page()

elif st.session_state.stage == "verify_diagrams":
    require_admin()
    img_qs = [q for q in all_questions if q.get("images")]
    tot_imgs = sum(len(q["images"]) for q in img_qs)
    ok_imgs = sum(1 for q in img_qs for img in q["images"] if resolve_figure(img))

    h1, h2 = st.columns([3.5, 1.5])
    with h1:
        st.markdown(f"#### 🖼️ Diagram Question Verification ({len(img_qs)} Questions | {ok_imgs}/{tot_imgs} Figures Found)")
    with h2:
        if st.button("🚀 Test These in Practice Mode", type="primary", width="stretch"):
            request_start(img_qs, "Practice Mode (Instant Answer & Explanation)", "Admin — Diagram Questions Check", "unit")
            st.rerun()

    for idx_i, q in enumerate(img_qs, 1):
        missing = [img for img in q["images"] if not resolve_figure(img)]
        status_tag = "✅ Figure OK" if not missing else f"❌ Missing: {', '.join(missing)}"
        with st.container(border=True):
            st.markdown(
                f"**{idx_i}. [{q['id']}] Unit {q.get('sub_unit', '-')} | {q.get('exam', 'PYQ')}** — `{status_tag}`"
            )
            q_imgs_only = [img for img in q.get("images", []) if img not in q.get("explanation", "")]
            render_rich_markdown(q.get("question", ""), extra_images=q_imgs_only)

            ca = q.get("answer", "")
            st.markdown("**Options:**")
            for opt_k in ("A", "B", "C", "D"):
                if opt_k in q.get("options", {}):
                    mark = "✅ " if opt_k == ca else ""
                    st.markdown(f"- {mark}**({opt_k})** {q['options'][opt_k]}")

            st.markdown(f"**Correct Answer:** `{ca}`")
            st.markdown("**Explanation:**")
            render_rich_markdown(q.get("explanation", ""))

# ---------------------------------------------------------------------------
# STAGE 3: RESULTS & FULL REVIEW DASHBOARD
# ---------------------------------------------------------------------------
elif st.session_state.stage == "results":
    qs = st.session_state.quiz_questions
    total_q = len(qs)
    answers = st.session_state.answers

    correct_cnt = sum(1 for q in qs if answers.get(q["id"]) == q.get("answer"))
    attempted_cnt = sum(1 for q in qs if q["id"] in answers)
    wrong_cnt = attempted_cnt - correct_cnt
    unattempted_cnt = total_q - attempted_cnt
    score = correct_cnt * 2
    max_score = total_q * 2
    accuracy = (correct_cnt / attempted_cnt * 100.0) if attempted_cnt else 0.0
    total_pct = (score / max_score * 100.0) if max_score else 0.0
    duration_sec = (st.session_state.end_time or time.time()) - (st.session_state.start_time or time.time())

    st.markdown(f"#### 📊 Performance Summary — {st.session_state.display_name}")

    k1, k2, k3, k4, k5, k6 = st.columns(6)
    k1.metric("Score", f"{score} / {max_score}", f"{total_pct:.1f}%")
    k2.metric("Correct", correct_cnt)
    k3.metric("Incorrect", wrong_cnt)
    k4.metric("Unattempted", unattempted_cnt)
    k5.metric("Accuracy", f"{accuracy:.1f}%")
    k6.metric("Time Taken", format_duration(duration_sec))

    # Adaptive Breakdown: Sub-Unit when Unit-wise, Unit when Year-wise
    is_unit_scope = st.session_state.quiz_scope_type == "unit"
    group_heading = "Sub-Unit Breakdown" if is_unit_scope else "Unit-Wise Breakdown"
    col_label = "Sub-Unit" if is_unit_scope else "Unit"
    st.markdown(f"**📈 {group_heading}**")

    grp_stats: dict[str, dict[str, int]] = defaultdict(
        lambda: {"total": 0, "attempted": 0, "correct": 0, "wrong": 0}
    )
    for q in qs:
        key = (
            f"Unit {q.get('sub_unit', '-')}"
            if is_unit_scope
            else f"Unit {q.get('chapter', '-')}: {q.get('chapter_title', '')}"
        )
        grp_stats[key]["total"] += 1
        ans = answers.get(q["id"])
        if ans:
            grp_stats[key]["attempted"] += 1
            if ans == q.get("answer"):
                grp_stats[key]["correct"] += 1
            else:
                grp_stats[key]["wrong"] += 1

    table_rows = []
    for gk in sorted(grp_stats.keys(), key=natural_sort_key):
        d = grp_stats[gk]
        g_acc = f"{(d['correct'] / d['attempted'] * 100):.1f}%" if d["attempted"] else "–"
        table_rows.append(
            {
                col_label: gk,
                "Questions": d["total"],
                "Attempted": d["attempted"],
                "Correct": d["correct"],
                "Wrong": d["wrong"],
                "Marks": f"{d['correct'] * 2} / {d['total'] * 2}",
                "Accuracy": g_acc,
            }
        )
    st.table(table_rows)

    # Action Buttons
    csv_buf = io.StringIO()
    writer = csv.writer(csv_buf)
    writer.writerow(["No", "ID", "Sub-Unit", "Exam", "Your Answer", "Correct Answer", "Status", "Marks"])
    for i, q in enumerate(qs, 1):
        ua = answers.get(q["id"], "")
        ca = q.get("answer", "")
        st_txt = "Correct" if ua == ca else ("Unattempted" if not ua else "Incorrect")
        writer.writerow([i, q["id"], q.get("sub_unit", ""), q.get("exam", ""), ua, ca, st_txt, 2 if ua == ca else 0])

    safe_slug = re.sub(r"[^A-Za-z0-9]+", "_", st.session_state.quiz_label).strip("_").lower()
    a1, a2, a3 = st.columns(3)
    with a1:
        st.download_button(
            "⬇️ Download Scorecard (CSV)",
            data=csv_buf.getvalue().encode("utf-8"),
            file_name=f"ugc_net_{safe_slug}_results.csv",
            mime="text/csv",
            width="stretch",
        )
    with a2:
        wrong_qs = [q for q in qs if answers.get(q["id"]) != q.get("answer")]
        if st.button(
            f"🔁 Retry Wrong & Unattempted ({len(wrong_qs)})",
            disabled=(len(wrong_qs) == 0),
            width="stretch",
        ):
            request_start(
                wrong_qs,
                "Practice Mode (Instant Answer & Explanation)",
                f"Retry — {st.session_state.quiz_label}",
                st.session_state.quiz_scope_type,
            )
            st.rerun()
    with a3:
        if st.button("🏠 Start New Quiz", type="primary", width="stretch"):
            st.session_state.stage = "setup"
            st.rerun()

    # Detailed Question Review
    st.divider()
    st.markdown("**🔍 Detailed Answer & Explanation Review**")
    review_filter = st.radio(
        "Filter review:",
        options=["All", "Incorrect Only", "Unattempted Only", "Correct Only", "Marked for Review"],
        horizontal=True,
        label_visibility="collapsed",
    )

    shown_count = 0
    for i, q in enumerate(qs, 1):
        qid = q["id"]
        ua = answers.get(qid)
        ca = q.get("answer", "")
        is_corr = ua == ca
        is_unatt = ua is None
        is_mk = qid in st.session_state.marked

        if review_filter == "Incorrect Only" and (is_corr or is_unatt):
            continue
        if review_filter == "Unattempted Only" and not is_unatt:
            continue
        if review_filter == "Correct Only" and not is_corr:
            continue
        if review_filter == "Marked for Review" and not is_mk:
            continue

        shown_count += 1
        badge = "✅ Correct" if is_corr else ("⚪ Unattempted" if is_unatt else "❌ Incorrect")
        header_txt = f"Q{i} [{qid} | {q.get('exam', '')}] — {badge}  (Your: {ua or '–'} | Correct: {ca})"

        with st.expander(header_txt, expanded=(not is_corr and shown_count <= 3)):
            q_imgs_only = [img for img in q.get("images", []) if img not in q.get("explanation", "")]
            render_rich_markdown(q.get("question", ""), extra_images=q_imgs_only)
            st.markdown("**Options:**")
            for opt_k in ("A", "B", "C", "D"):
                if opt_k in q.get("options", {}):
                    prefix = "✅ " if opt_k == ca else ("❌ " if opt_k == ua and ua != ca else "")
                    st.markdown(f"- {prefix}**({opt_k})** {q['options'][opt_k]}")
            st.markdown(f"**Correct Answer:** `{ca}`")
            st.markdown("**Explanation:**")
            render_rich_markdown(q.get("explanation", ""))

    if shown_count == 0:
        st.info(f"No questions match the filter '{review_filter}'.")