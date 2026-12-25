# main-32-render.py — Render Free 向け軽量版（main-31-slim ベース）
# 変更点はこの4行だけ（ほかはユーザーの貼り付け版と同一）:
#   MEDIA_CACHE_MB 既定 256 -> 32（Render Free は RAM 512MB）
#   _ENG_SEG_MAX_BYTES 128MB -> 32MB（固定値のため直書き変更）
#   UNI_PREFETCH_INIT 既定 6 -> 0 / UNI_PREFETCH_AHEAD 既定 3 -> 1（先読み抑制）
# 環境変数で上書き可。帯域は Render Free 月5GB まで（400MB動画なら月12本目安）。
# 15分無操作でスリープし、復帰に約1分。
from flask import (
    Flask,
    request,
    Response,
    session,
    jsonify,
    redirect,
)
import requests
from curl_cffi import requests as crequests
from concurrent.futures import (
    ThreadPoolExecutor,
    as_completed,
    TimeoutError as FuturesTimeout,
)
from bs4 import BeautifulSoup
from urllib.parse import (
    urljoin,
    urlparse,
    urlunparse,
    quote,
    unquote,
    parse_qsl,
    urlencode,
)
from werkzeug.serving import run_simple
import chardet
import mimetypes
import uuid
import urllib3
import re
import io
import socket
import time
import os
import gzip
import logging
import threading
import base64
import ipaddress
import json
import secrets
import hmac
import string
import random
import urllib.parse
from flask_compress import Compress


# static_folder=None: Flask既定の /static/<filename> ルートが
# 上流サイトの /static/... へのpath-styleリクエストを横取りして
# 404にしていた (ESモジュールの import '/static/js/x.js' 等)。
# リレー自身の静的ファイルは無いので無効化する。
app = Flask(__name__, static_folder=None)
Compress(app)

app.config["COMPRESS_MIMETYPES"] = [
    "text/html",
    "text/css",
    "text/plain",
    "application/json",
    "application/javascript",
    "text/javascript",
    "image/svg+xml",
]

app.config.update(
    SESSION_COOKIE_NAME="relay_session",
    SESSION_COOKIE_SAMESITE="Lax",
    SESSION_COOKIE_HTTPONLY=True,
    SESSION_COOKIE_SECURE=os.environ.get("SESSION_COOKIE_SECURE", "0") == "1",
    MAX_CONTENT_LENGTH=int(os.environ.get("MAX_UPLOAD_MB", "64")) * 1024 * 1024,
)

urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

# 既定は ERROR（INFO ログは出さない）。LOG_LEVEL が未設定・空・不正値でも
# 必ず ERROR にフォールバックさせる。デバッグ時のみ LOG_LEVEL=INFO を明示する。
_LOG_LEVEL = (os.environ.get("LOG_LEVEL") or "ERROR").strip().upper()
if _LOG_LEVEL not in ("DEBUG", "INFO", "WARNING", "ERROR", "CRITICAL"):
    _LOG_LEVEL = "ERROR"

logging.basicConfig(
    level=_LOG_LEVEL,
    format="%(asctime)s %(levelname)s %(message)s",
)
logging.getLogger("werkzeug").setLevel(logging.ERROR)

log = logging.getLogger("relay")

app.secret_key = os.environ.get("SESSION_SECRET") or secrets.token_hex(32)
if not os.environ.get("SESSION_SECRET"):
    log.warning(
        "SESSION_SECRET 未設定: 起動ごとにランダム鍵を使用（再起動でセッション全喪失）"
    )

UPSTREAM_VERIFY = os.environ.get("UPSTREAM_VERIFY", "0") == "1"
DISABLE_SW = os.environ.get("DISABLE_SW", "1") == "1"

# クライアント側トレース。既定OFF（重い）。TRACE=1 で有効。

# トップレベル遷移でプライベートアドレスを許可するか。
# 0（既定）= グローバルアドレスのみ許可（SSRF対策）
# 1 = 127.0.0.1 / 192.168.x.x なども許可
ALLOW_PRIVATE = os.environ.get("ALLOW_PRIVATE", "0") == "1"

# javascript:void(0) の広告オーバーレイに実URLを差し込む
UNHIJACK_VOID = os.environ.get("UNHIJACK_VOID", "1") == "1"
# upstream = コピー結果が素の m3u8（Referer を見ないクライアント向け）
# proxy = コピー結果がリレー経由（既定。Referer 制限に強い）
UNHIJACK_HREF = os.environ.get("UNHIJACK_HREF", "proxy").strip().lower()
if UNHIJACK_HREF not in ("upstream", "proxy"):
    UNHIJACK_HREF = "proxy"

# 広告SDK（外部 /vh4/ ローダ）の除去と、再生ページへの強制直行。
# 既定OFF: 除去・直行は再生を壊す事故の元なので、止めたいときだけ
# 環境変数で明示的に有効化する。通常の強制遷移対策は下の POPUP_GUARD が担う。

# 汎用ポップアップガード（保護スクリプト側で動作）:
# off = 何もしない
# observe = 意図と一致しない window.open / クリック直後のトップ遷移を
# トレースに記録するだけ（誤検知の確認用）
# block = 一致しないものを遮断し、window.open にはダミーwindowを返す
# 広告やSDK自体は消さないので、広告ゲート型の再生ハンドシェイクは壊れない。
POPUP_GUARD = os.environ.get("POPUP_GUARD", "block").strip().lower()
if POPUP_GUARD not in ("off", "observe", "block"):
    POPUP_GUARD = "block"
POPUP_GUARD_ALLOW_HOSTS = {
    h.strip().lower()
    for h in os.environ.get("POPUP_GUARD_ALLOW", "").split(",")
    if h.strip()
}
# 通す判定の新規タブ遷移をフレーム内遷移へ変換する（ヘッダ注記参照）
POPUP_GUARD_SAME_FRAME = os.environ.get("POPUP_GUARD_SAME_FRAME", "1") == "1"
# void アンカー起点の外部遷移を遮断する（ヘッダ注記参照）
POPUP_GUARD_BLOCK_VOID = os.environ.get("POPUP_GUARD_BLOCK_VOID", "1") == "1"
# クリック起点の外部トップ遷移を遮断する（ヘッダ注記参照）
POPUP_GUARD_BLOCK_EXTERNAL = os.environ.get("POPUP_GUARD_BLOCK_EXTERNAL", "1") == "1"
# 広告カード（item-box + 全アンカー void + openPage）を検索リンク化する
PROMO_CARD_RESCUE = os.environ.get("PROMO_CARD_RESCUE", "1") == "1"


# ============================================================================
# 指紋まわり
# ============================================================================
_CHROME_TARGETS = {
    99: "chrome99",
    100: "chrome100",
    101: "chrome101",
    104: "chrome104",
    107: "chrome107",
    110: "chrome110",
    116: "chrome116",
    119: "chrome119",
    120: "chrome120",
    123: "chrome123",
    124: "chrome124",
    131: "chrome131",
    133: "chrome133a",
    136: "chrome136",
    142: "chrome142",
    145: "chrome145",
    146: "chrome146",
    150: "chrome150",
}

_FIREFOX_TARGETS = ["firefox144", "firefox135", "firefox133", "firefox110"]
_SAFARI_TARGETS = ["safari18_0", "safari17_2_ios", "safari17_0", "safari15_5"]

CF_IMPERSONATE = os.environ.get("CF_IMPERSONATE", "chrome146").strip() or "chrome146"
ACCEPT_ENCODING = os.environ.get("ACCEPT_ENCODING", "gzip, deflate, br, zstd")

# ---- 接続リトライ制御（直書き） ----
CONNECT_TIMEOUT = 8.0
DEGRADED_CONNECT_TIMEOUT = 4.0
RETRY_ATTEMPTS = 2
RETRY_BACKOFF = 0.4
HOST_FAIL_WINDOW = 30.0
HOST_FAIL_THRESHOLD = 3

# ---- 画像向け（画質優先） ----
IMAGE_READ_TIMEOUT = 45.0
RETRY_ATTEMPTS_IMAGE = 3
IMAGE_RETRY_STATUS = {408, 425, 429, 500, 502, 503, 504}

# 接続失敗時に退避するホスト（同一CDNの別名）
HOST_FALLBACKS = {
    "res.lldtu4.top": "res2.lldtu4.top",
    "res2.lldtu4.top": "res.lldtu4.top",
    "video.lldvideo1.top": "res2.lldtu4.top",
}

_STREAM_EXT = {
    ".mp4",
    ".m4v",
    ".webm",
    ".mkv",
    ".mov",
    ".avi",
    ".ts",
    ".m2ts",
    ".m4s",
    ".mp3",
    ".m4a",
    ".aac",
    ".ogg",
    ".oga",
    ".opus",
    ".flac",
    ".wav",
}

_IMAGE_EXT = {
    ".jpg",
    ".jpeg",
    ".jpe",
    ".jfif",
    ".png",
    ".apng",
    ".gif",
    ".webp",
    ".avif",
    ".bmp",
    ".ico",
    ".svg",
    ".tif",
    ".tiff",
    ".heic",
    ".heif",
}


def _major_from_target(target):
    m = re.search(r"(\d+)", target or "")
    return int(m.group(1)) if m else 146


def impersonate_for_major(major):
    if not major:
        return CF_IMPERSONATE
    if major in _CHROME_TARGETS:
        return _CHROME_TARGETS[major]
    lower = [v for v in _CHROME_TARGETS if v <= major]
    if lower:
        return _CHROME_TARGETS[max(lower)]
    return _CHROME_TARGETS[min(_CHROME_TARGETS)]


def chrome_major_from_ua(ua):
    m = re.search(r"(?:HeadlessChrome|Chrome|CriOS|Edg|EdgA|OPR)/(\d+)", ua or "")
    return int(m.group(1)) if m else None


def chrome_ua_for_major(major, platform="Windows"):
    if platform == "Linux":
        plat = "X11; Linux x86_64"
    elif platform == "macOS":
        plat = "Macintosh; Intel Mac OS X 10_15_7"
    elif platform == "Android":
        plat = "Linux; Android 14; Pixel 8"
    else:
        plat = "Windows NT 10.0; Win64; x64"
    return (
        f"Mozilla/5.0 ({plat}) AppleWebKit/537.36 (KHTML, like Gecko) "
        f"Chrome/{major}.0.0.0 Safari/537.36"
    )


def sec_ch_ua_for_major(major):
    brand = "24" if major >= 113 else "99"
    return (
        f'"Google Chrome";v="{major}", "Chromium";v="{major}", '
        f'"Not_A Brand";v="{brand}"'
    )


def platform_from_ua(ua):
    ua = ua or ""
    if "Android" in ua:
        return "Android", "?1"
    if "iPhone" in ua or "iPad" in ua:
        return "iOS", "?1"
    if "Windows" in ua:
        return "Windows", "?0"
    if "Macintosh" in ua or "Mac OS X" in ua:
        return "macOS", "?0"
    if "CrOS" in ua:
        return "Chrome OS", "?0"
    if "Linux" in ua:
        return "Linux", "?0"
    return "Windows", "?0"


def impersonate_for_ua(ua):
    ua = ua or ""
    major = chrome_major_from_ua(ua)
    if major:
        return impersonate_for_major(major)
    if "Firefox/" in ua:
        return _FIREFOX_TARGETS[0]
    if "Safari/" in ua:
        return _SAFARI_TARGETS[0]
    return CF_IMPERSONATE


def fp_from_ua(ua):
    ua = (ua or "").strip()
    if not ua:
        return None
    major = chrome_major_from_ua(ua)
    platform, mobile = platform_from_ua(ua)
    if not major:
        return {
            "ua": ua,
            "impersonate": impersonate_for_ua(ua),
            "sec_ch_ua": None,
            "sec_ch_ua_mobile": None,
            "sec_ch_ua_platform": None,
        }
    return {
        "ua": ua,
        "impersonate": impersonate_for_major(major),
        "sec_ch_ua": sec_ch_ua_for_major(major),
        "sec_ch_ua_mobile": mobile,
        "sec_ch_ua_platform": f'"{platform}"',
    }


_FP_MAJOR = _major_from_target(CF_IMPERSONATE)
REAL_CHROME_UA = chrome_ua_for_major(_FP_MAJOR)
SEC_CH_UA = sec_ch_ua_for_major(_FP_MAJOR)

# Optional outbound proxy. For Cloudflare WARP via warp.sh, set this to
# socks5h://127.0.0.1:40000 or http://127.0.0.1:40001.
UPSTREAM_PROXY_URL = os.environ.get("UPSTREAM_PROXY_URL", "").strip()
WEBSOCKET_PROXY_URL = os.environ.get("WEBSOCKET_PROXY_URL", "").strip()


def upstream_proxy_map():
    """Return the proxy mapping used by curl_cffi/requests, or None."""
    if not UPSTREAM_PROXY_URL:
        return None
    return {"http": UPSTREAM_PROXY_URL, "https": UPSTREAM_PROXY_URL}


def browser_fingerprint(req):
    ua = (req.headers.get("User-Agent") or "").strip()
    if not ua:
        return None
    major = chrome_major_from_ua(ua)
    platform, mobile = platform_from_ua(ua)
    if not major:
        return {
            "ua": ua,
            "impersonate": impersonate_for_ua(ua),
            "sec_ch_ua": (req.headers.get("sec-ch-ua") or "").strip() or None,
            "sec_ch_ua_mobile": None,
            "sec_ch_ua_platform": None,
        }
    return {
        "ua": ua,
        "impersonate": impersonate_for_major(major),
        "sec_ch_ua": (req.headers.get("sec-ch-ua") or "").strip()
        or sec_ch_ua_for_major(major),
        "sec_ch_ua_mobile": (req.headers.get("sec-ch-ua-mobile") or mobile).strip(),
        "sec_ch_ua_platform": (
            req.headers.get("sec-ch-ua-platform") or f'"{platform}"'
        ).strip(),
    }


# ============ 公開URLの解決と表示 ============
def _public_domains():
    out = []
    for key in ("REPLIT_DEV_DOMAIN", "REPLIT_DOMAINS"):
        for value in os.environ.get(key, "").split(","):
            value = value.strip()
            if value and value not in out:
                out.append(value)
    return out


def _public_urls(port):
    override = os.environ.get("PUBLIC_URL", "").strip().rstrip("/")
    if override:
        return [override]
    urls = ["https://" + d for d in _public_domains()]
    if not urls:
        slug = os.environ.get("REPL_SLUG", "").strip()
        owner = os.environ.get("REPL_OWNER", "").strip()
        if slug and owner:
            urls.append(f"https://{slug}.{owner}.repl.co")
    urls.append(f"http://127.0.0.1:{port}")
    return urls


def print_startup_banner(port):
    is_replit = bool(os.environ.get("REPL_ID") or _public_domains())
    bar = "=" * 64
    lines = ["", bar, "  Web Relay 起動", bar]
    for url in _public_urls(port):
        lines.append("  " + url)
    lines.append("-" * 64)
    lines.append(f"  fingerprint: {CF_IMPERSONATE} / UA Chrome/{_FP_MAJOR}")
    lines.append(f"  Accept-Encoding: {ACCEPT_ENCODING}")
    lines.append("  cf clearance: ブラウザ回収方式")
    lines.append(f"  upstream proxy: {UPSTREAM_PROXY_URL or 'OFF'}")
    lines.append(
        f"  popup guard: {POPUP_GUARD} "
        f"same_frame={'ON' if POPUP_GUARD_SAME_FRAME else 'OFF'} "
        f"block_void={'ON' if POPUP_GUARD_BLOCK_VOID else 'OFF'} "
        f"block_external={'ON' if POPUP_GUARD_BLOCK_EXTERNAL else 'OFF'}"
    )
    lines.append(
        f"  connect={CONNECT_TIMEOUT}s degraded={DEGRADED_CONNECT_TIMEOUT}s "
        f"retry={RETRY_ATTEMPTS} backoff={RETRY_BACKOFF}s"
    )
    lines.append(
        f"  image: read={IMAGE_READ_TIMEOUT}s retry={RETRY_ATTEMPTS_IMAGE} "
        f"cache_item={MEDIA_CACHE_ITEM_MAX // 1024}KiB "
        f"cache_total={MEDIA_CACHE_MAX_BYTES // (1024 * 1024)}MiB"
    )
    lines.append(f"  host fallback: {len(HOST_FALLBACKS)} rule(s)")
    lines.append(
        f"  private addr: {'ALLOW' if ALLOW_PRIVATE else 'BLOCK (トップレベル遷移)'}"
    )
    lines.append("  debug: REQ / rewrite: / f=create: / f=worker をログ")
    lines.append("         /__relay/status で状態確認")
    if not os.environ.get("SESSION_SECRET"):
        lines.append("  !! SESSION_SECRET 未設定（ランダム鍵。再起動でセッション消失）")
    if is_replit:
        lines.append("  Replit: 上のURLを開いてください（初回はPortsの公開承認が必要）")
    lines += [bar, ""]
    print("\n".join(lines), flush=True)


# ============ DNSキャッシング ============
_dns_cache = {}
_dns_cache_lock = threading.Lock()
_dns_cache_ttl = 300
_original_getaddrinfo = socket.getaddrinfo


def patched_getaddrinfo(host, port=0, family=0, socktype=0, proto=0, flags=0):
    key = (host, port, family, socktype, proto, flags)
    now = time.time()
    with _dns_cache_lock:
        hit = _dns_cache.get(key)
        if hit is not None and now - hit[0] < _dns_cache_ttl:
            return hit[1]
    result = _original_getaddrinfo(host, port, family, socktype, proto, flags)
    # ★ IPv6 が死んでいる環境対策: AF_INET を先頭に寄せる
    if family in (0, socket.AF_UNSPEC) and len(result) > 1:
        result = sorted(result, key=lambda ai: 0 if ai[0] == socket.AF_INET else 1)
    with _dns_cache_lock:
        _dns_cache[key] = (now, result)
        if len(_dns_cache) > 1024:
            cutoff = now - _dns_cache_ttl
            for k in [k for k, v in _dns_cache.items() if v[0] < cutoff]:
                _dns_cache.pop(k, None)
    return result


socket.getaddrinfo = patched_getaddrinfo


# ============ 圧縮まわり ============
def _try_zstd(body):
    try:
        import zstandard

        return zstandard.ZstdDecompressor().decompress(body)
    except Exception:
        pass
    try:
        from compression import zstd as _zstd

        return _zstd.decompress(body)
    except Exception:
        pass
    return None


def read_body(resp, streamed):
    if not streamed:
        return resp.content
    try:
        return b"".join(resp.iter_content())
    finally:
        try:
            resp.close()
        except Exception:
            pass


def materialize_body(resp, streamed):
    """body と「まだ圧縮されたままの符号化名」を返す。

    curl がデコード済みでも Content-Encoding ヘッダは残るので、
    マジックバイトで未デコードを判定する。未デコードならヘッダを残して
    ブラウザに任せる（Chromeはzstdを解ける）。
    """
    body = read_body(resp, streamed)
    ce = (resp.headers.get("Content-Encoding") or "").strip().lower()
    if ce in ("", "identity"):
        return body, ""
    if ce == "zstd" and body[:4] == b"\x28\xb5\x2f\xfd":
        fixed = _try_zstd(body)
        if fixed is None:
            return body, "zstd"
        return fixed, ""
    if ce == "gzip" and body[:2] == b"\x1f\x8b":
        try:
            return gzip.decompress(body), ""
        except Exception:
            return body, "gzip"
    return body, ""


# ============ メディア応答キャッシュ ============
_media_cache = {}
_media_cache_lock = threading.Lock()
_media_cache_size = 0
MEDIA_CACHE_MAX_BYTES = int(os.environ.get("MEDIA_CACHE_MB", "32")) * 1024 * 1024
MEDIA_CACHE_ITEM_MAX = 8 * 1024 * 1024
MEDIA_CACHE_TTL = 1800


def _media_cache_evict():
    global _media_cache_size
    while _media_cache_size > MEDIA_CACHE_MAX_BYTES and _media_cache:
        oldest = min(_media_cache, key=lambda k: _media_cache[k]["t"])
        _media_cache_size -= len(_media_cache.pop(oldest)["body"])


def media_cache_get(key):
    now = time.time()
    with _media_cache_lock:
        entry = _media_cache.get(key)
        if not entry:
            return None
        if now - entry["t"] > MEDIA_CACHE_TTL:
            del _media_cache[key]
            return None
        return entry


def media_cache_put(key, headers, body):
    global _media_cache_size
    if len(body) > MEDIA_CACHE_ITEM_MAX:
        return
    with _media_cache_lock:
        old = _media_cache.get(key)
        if old:
            _media_cache_size -= len(old["body"])
        _media_cache[key] = {"h": headers, "body": body, "t": time.time()}
        _media_cache_size += len(body)
        _media_cache_evict()


_LONG_CACHE_TYPES = ("image/", "font/", "video/", "audio/")


def apply_cache_headers(headers_list, content_type, status=200, force_images=False):
    if status != 200:
        return headers_list
    ct = (content_type or "").lower()
    is_image = ct.startswith("image/")
    if force_images and is_image:
        headers_list = [(k, v) for k, v in headers_list if k.lower() != "cache-control"]
        headers_list.append(("Cache-Control", "public, max-age=2592000, immutable"))
        return headers_list
    if any(k.lower() == "cache-control" for k, _ in headers_list):
        return headers_list
    if ct.startswith(_LONG_CACHE_TYPES) or "font" in ct:
        headers_list.append(("Cache-Control", "public, max-age=259200"))
    elif "text/css" in ct or "javascript" in ct:
        headers_list.append(("Cache-Control", "public, max-age=86400"))
    return headers_list


# ============ CSS URL書き換え ============
_CSS_URL_RE = re.compile(r'url\(\s*(["\']?)([^)"\']+?)\1\s*\)', re.IGNORECASE)
_CSS_IMPORT_URL_RE = re.compile(
    r'@import\s+url\(\s*(["\']?)([^)"\']+?)\1\s*\)', re.IGNORECASE
)
_CSS_IMPORT_STR_RE = re.compile(r'@import\s+(["\'])([^"\']+)\1', re.IGNORECASE)


def rewrite_css_urls(css_text, base_url):
    def replace_url(m):
        q = m.group(1)
        url = m.group(2).strip()
        if not url or url.startswith("data:") or url.startswith("#"):
            return m.group(0)
        return (
            f"url({q}/go?url=" + quote(str(abs_url(base_url, url)), safe="") + f"{q})"
        )

    def replace_import_url(m):
        q = m.group(1)
        url = m.group(2).strip()
        if not url or url.startswith("data:"):
            return m.group(0)
        return (
            f"@import url({q}/go?url="
            + quote(str(abs_url(base_url, url)), safe="")
            + f"{q})"
        )

    def replace_import_str(m):
        q = m.group(1)
        url = m.group(2).strip()
        if not url or url.startswith("data:"):
            return m.group(0)
        return (
            f"@import {q}/go?url="
            + quote(str(abs_url(base_url, url)), safe="")
            + f"{q}"
        )

    css_text = _CSS_IMPORT_URL_RE.sub(replace_import_url, css_text)
    css_text = _CSS_IMPORT_STR_RE.sub(replace_import_str, css_text)
    css_text = _CSS_URL_RE.sub(replace_url, css_text)
    return css_text


# ============ HLSプレイリストURL書き換え ============
_HLS_URI_ATTRIBUTE_RE = re.compile(r'(\bURI\s*=\s*)(["\'])(.*?)\2', re.IGNORECASE)


def rewrite_hls_manifest(manifest_text, base_url):
    rewritten_lines = []
    for line in manifest_text.splitlines():
        stripped = line.strip()
        if not stripped:
            rewritten_lines.append(line)
            continue
        if stripped.startswith("#"):
            rewritten_lines.append(
                _HLS_URI_ATTRIBUTE_RE.sub(
                    lambda m: m.group(1)
                    + m.group(2)
                    + make_proxy_url(m.group(3), base_url)
                    + m.group(2),
                    line,
                )
            )
            continue
        leading = line[: len(line) - len(line.lstrip())]
        trailing = line[len(line.rstrip()) :]
        rewritten_lines.append(leading + make_proxy_url(stripped, base_url) + trailing)
    return "\n".join(rewritten_lines)


# ============ Link / Refresh ヘッダ書き換え ============
def rewrite_link_header(value, base_url):
    if not value:
        return value
    out = []
    for part in re.split(r",(?=\s*<)", value):
        m = re.match(r"^(\s*)<([^>]*)>([\s\S]*)$", part)
        if not m:
            out.append(part)
            continue
        url = m.group(2).strip()
        if not url or url.startswith(("data:", "javascript:", "mailto:", "tel:")):
            out.append(part)
            continue
        out.append(m.group(1) + "<" + make_proxy_url(url, base_url) + ">" + m.group(3))
    return ",".join(out)


_REFRESH_RE = re.compile(
    r"^(\s*[\d.]+\s*;\s*url\s*=\s*)(['\"]?)([^'\"]*?)\2\s*$", re.IGNORECASE
)


def rewrite_refresh_header(value, base_url):
    if not value:
        return value
    m = _REFRESH_RE.match(value)
    if not m:
        return value
    return (
        m.group(1)
        + m.group(2)
        + make_proxy_url(m.group(3).strip(), base_url)
        + m.group(2)
    )


def fixup_response_headers(headers_list, base_url):
    out = []
    for k, v in headers_list:
        lk = k.lower()
        if lk == "link":
            v = rewrite_link_header(v, base_url)
        elif lk == "refresh":
            v = rewrite_refresh_header(v, base_url)
        out.append((k, v))
    return out


# ============ CSS並行取得 ============
_css_executor = ThreadPoolExecutor(max_workers=8)


def fetch_css_content(css_url, headers, cookies, impersonate):
    try:
        resp = crequests.get(
            css_url,
            impersonate=impersonate,
            headers=headers,
            cookies=cookies or None,
            timeout=(CONNECT_TIMEOUT, 12),
            verify=UPSTREAM_VERIFY,
            accept_encoding=ACCEPT_ENCODING,
            proxies=upstream_proxy_map(),
        )
        if resp.status_code == 200:
            body, _ = materialize_body(resp, False)
            enc = guess_charset_from_bytes(body, resp.headers)
            try:
                css_text = body.decode(enc, errors="replace")
            except LookupError:
                css_text = body.decode("utf-8", errors="replace")
            css_text = rewrite_css_urls(css_text, css_url)
            return {
                "url": css_url,
                "content": css_text,
                "size": len(body),
                "should_inline": len(body) < 12288,
            }
    except Exception:
        log.debug("css fetch failed: %s", css_url, exc_info=True)
    return {"url": css_url, "content": None, "size": 0, "should_inline": False}


def process_css_links(css_urls, headers, cookies, impersonate):
    futures = {
        _css_executor.submit(fetch_css_content, u, headers, cookies, impersonate): u
        for u in css_urls
    }
    results = []
    try:
        for future in as_completed(futures, timeout=15):
            try:
                results.append(future.result())
            except Exception:
                results.append(
                    {
                        "url": futures[future],
                        "content": None,
                        "size": 0,
                        "should_inline": False,
                    }
                )
    except FuturesTimeout:
        for f in futures:
            if f.done():
                try:
                    results.append(f.result())
                except Exception:
                    pass
        log.info("css batch timeout: %d/%d", len(results), len(futures))
    return results


# ============ Cloudflare レイヤ ============
CF_TTL = 1500
BROWSER_CLEARANCE_TTL = 3600
_cf_store = {}
_cf_cooldown = {}
_cf_pending = {}
_cf_loop_count = {}
_cf_challenge_at = {}
_cf_lock = threading.Lock()


def cf_entry_for(host):
    with _cf_lock:
        entry = _cf_store.get(host)
        if not entry:
            return None
        if time.time() - entry["ts"] < entry.get("ttl", CF_TTL):
            return entry
        del _cf_store[host]
    return None


_COOKIE_NAME_OK = re.compile(r"^[!#$%&'*+\-.^_`|~0-9A-Za-z]{1,128}$")


def _clean_cookies(cookies):
    """URLを名前したクッキー等、不正な名前/値を落とす。

    サイトが再生位置などを URL名クッキーで保存することがあり、
    それをそのまま Cookie ヘッダで送り返すと上流が 520 を返す
    ことがある (main-52)。
    """
    out = {}
    for k, v in (cookies or {}).items():
        k = str(k).strip()
        v = str(v)
        if not _COOKIE_NAME_OK.match(k):
            continue
        if len(v) > 4096 or any(c in v for c in ";\r\n"):
            continue
        out[k] = v
    return out


def cf_cookies_for(host):
    entry = cf_entry_for(host)
    return entry["cookies"] if entry else {}


def cf_fingerprint_for(host):
    entry = cf_entry_for(host)
    return entry.get("fp") if entry else None


def invalidate_cf(host):
    with _cf_lock:
        _cf_store.pop(host, None)
        _cf_cooldown.pop(host, None)


def drop_clearance(host, names=("cf_clearance", "__cf_bm")):
    with _cf_lock:
        entry = _cf_store.get(host)
        if not entry:
            return
        for n in names:
            entry["cookies"].pop(n, None)
    log.info("dropped stale clearance for %s", host)


def store_clearance(host, cookies, fp, source, ttl, replace=False):
    with _cf_lock:
        entry = _cf_store.get(host) or {}
        keep = (
            entry.get("fp")
            if entry.get("source") == "flaresolverr"
            and time.time() - entry.get("ts", 0) < CF_TTL
            else None
        )
        incoming = _clean_cookies(cookies)
        if replace:
            # ブラウザの document.cookie は「今そこにある全部」なので、
            # 送られてこなかったものは削除されたとみなす。
            # ただし CF 系はレスポンスから拾った直後の可能性があるので残す。
            merged = {
                k: v
                for k, v in _clean_cookies(entry.get("cookies")).items()
                if k.startswith("cf_") or k == "__cf_bm"
            }
            merged.update(incoming)
        else:
            merged = _clean_cookies(entry.get("cookies"))
            merged.update(incoming)
        _cf_store[host] = {
            "cookies": merged,
            "ua": (keep or fp)["ua"],
            "fp": keep or fp,
            "ts": time.time(),
            "ttl": ttl,
            "source": entry.get("source") if keep else source,
        }


def _probe_clearance(url, cookies, fp):
    try:
        r = crequests.get(
            url,
            impersonate=fp["impersonate"],
            headers={
                "User-Agent": fp["ua"],
                "sec-ch-ua": fp["sec_ch_ua"],
                "sec-ch-ua-mobile": fp["sec_ch_ua_mobile"],
                "sec-ch-ua-platform": fp["sec_ch_ua_platform"],
                "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
                "Accept-Language": "ja-JP,ja;q=0.9,en-US;q=0.8",
            },
            cookies=cookies,
            timeout=(CONNECT_TIMEOUT, 25),
            verify=UPSTREAM_VERIFY,
            allow_redirects=True,
            accept_encoding=ACCEPT_ENCODING,
            proxies=upstream_proxy_map(),
        )
        return (not looks_like_cf(r)), r.status_code
    except Exception as exc:
        log.info("clearance probe error: %s", exc)
        return False, 0


def ensure_cf_clearance(host, url):
    if cf_entry_for(host):
        return cf_cookies_for(host)
    return {}


def looks_like_cf(resp, body_hint=None):
    if (resp.headers.get("cf-mitigated") or "").lower() == "challenge":
        return True
    if resp.status_code in (403, 429, 503):
        if resp.headers.get("cf-ray"):
            return True
        if (resp.headers.get("server") or "").lower() == "cloudflare":
            return True
    # Turnstile managed challenge can return 200 with challenge HTML
    if resp.status_code == 200 and resp.headers.get("cf-ray"):
        server = (resp.headers.get("server") or "").lower()
        if server == "cloudflare":
            ct = (resp.headers.get("Content-Type") or "").lower()
            if "html" in ct:
                # Check body for Turnstile / challenge markers
                if body_hint is not None:
                    text = (
                        body_hint
                        if isinstance(body_hint, str)
                        else body_hint.decode("utf-8", errors="replace")
                    )
                else:
                    try:
                        text = resp.text[:8000] if hasattr(resp, "text") else ""
                    except Exception:
                        text = ""
                if text:
                    _cf_markers = (
                        "cf-turnstile",
                        "challenges.cloudflare.com",
                        "__cf_chl_",
                        "cf_chl_opt",
                        "challenge-platform",
                        "セキュリティ検証",
                        "Checking if the site connection is secure",
                        "Verifying you are human",
                        "managed_checking",
                    )
                    for marker in _cf_markers:
                        if marker in text:
                            return True
    return False


def inject_cf(sess, host):
    for name, value in cf_cookies_for(host).items():
        try:
            sess.cookies.set(name, value, domain=host, path="/")
        except TypeError:
            try:
                sess.cookies.set(name, value)
            except Exception:
                pass
        except Exception:
            pass


def _cookie_prefix(host):
    """Per-host cookie namespace prefix: rk<len>_<base64url(host)>_ (prototype)."""
    import base64

    h = (host or "").strip().lower()
    if not h:
        return ""
    token = base64.urlsafe_b64encode(h.encode("utf-8")).decode("ascii").rstrip("=")
    return f"rk{len(token)}_{token}_"


def _prefix_cookie_name(name, host):
    pfx = _cookie_prefix(host)
    if not pfx or not name or name.startswith(pfx) or name.startswith("relay_"):
        return name
    return pfx + name


_COOKIE_PREFIX_RE = re.compile(r"^rk(\d+)_([A-Za-z0-9_-]+)_(.+)$")
_HTTP_ONLY = "HttpOnly"


def _decode_cookie_host(token):
    try:
        pad = "=" * (-len(token) % 4)
        return base64.urlsafe_b64decode(token + pad).decode("utf-8", "ignore").lower()
    except Exception:
        return ""


def browser_cookies_for(host, cookie_header):
    """プロキシへ送られてきた Cookie ヘッダから、そのホストの分だけ取り出す。

    名前空間プレフィックスにホストが埋まっているので、全サイト同居の
    ジャーからでもサイト間で混ざらない。
    """
    out = {}
    host = (host or "").lower()
    if not host or not cookie_header:
        return out
    for part in cookie_header.split(";"):
        part = part.strip()
        if not part or "=" not in part:
            continue
        name, value = part.split("=", 1)
        name = name.strip()
        m = _COOKIE_PREFIX_RE.match(name)
        if not m:
            continue
        if _decode_cookie_host(m.group(2)) != host:
            continue
        out[m.group(3)] = value
    return out


def build_cookie_header(host, incoming_cookie):
    """CF ストア + ブラウザ由来のクッキーを 1 本のヘッダにまとめる。

    main-53: ブラウザ由来分も _clean_cookies を通す。main-52 は
    CF ストアへの保存・harvest 側だけ掃除していたので、名前空間
    プレフィックス付きでブラウザのジャーに残った URL 名クッキーが
    あれば、プレフィックスを剥がした元の不正な名前のまま上流へ
    送られてしまう経路が残っていた。
    """
    merged = dict(cf_cookies_for(host) or {})
    merged.update(browser_cookies_for(host, incoming_cookie))
    merged = _clean_cookies(merged)
    if not merged:
        return ""
    return "; ".join(f"{k}={v}" for k, v in merged.items() if v != "")


def _jar_cookies(resp):
    try:
        return list(getattr(resp.cookies, "jar", resp.cookies))
    except Exception:
        return []


def _cookie_line(
    name,
    value,
    path,
    expires=None,
    max_age=None,
    secure=False,
    httponly=False,
    samesite="Lax",
):
    # Path は必ず "/" に寄せる。ブラウザから見たパスは常に /go なので、
    # 上流の Path=/admin 等をそのまま出すと二度と送信されなくなる。
    bits = [f"{name}={value}", "Path=/"]
    if max_age is not None:
        bits.append(f"Max-Age={max_age}")
    if expires:
        try:
            bits.append(
                "Expires="
                + time.strftime("%a, %d %b %Y %H:%M:%S GMT", time.gmtime(expires))
            )
        except Exception:
            pass
    if secure or request.is_secure:
        bits.append("Secure")
    if httponly:
        bits.append("HttpOnly")
    if samesite:
        bits.append(f"SameSite={samesite}")
    return "; ".join(bits)


def response_set_cookie_headers(resp):
    # Cookie isolation (prototype): namespace cookie names per response host
    # so all proxied sites no longer share one browser cookie jar.
    try:
        resp_host = urlparse(getattr(resp, "url", "") or "").hostname or ""
    except Exception:
        resp_host = ""
    out = []
    seen = set()
    for c in _jar_cookies(resp):
        name = getattr(c, "name", None)
        if not name or name in seen:
            continue
        seen.add(name)
        if not _COOKIE_NAME_OK.match(str(name)):
            # main-53: URL 名など不正な名前のクッキーはブラウザの
            # ジャーへ植えない (植わると次回以降そのまま送り返される)。
            continue
        value = getattr(c, "value", "") or ""
        expires = getattr(c, "expires", None)
        max_age = None
        if expires:
            left = int(expires - time.time())
            if left <= 0:
                max_age = 0
        out.append(
            (
                "Set-Cookie",
                _cookie_line(
                    _prefix_cookie_name(name, resp_host),
                    value,
                    "/",
                    expires=expires,
                    max_age=max_age,
                    secure=bool(getattr(c, "secure", False)),
                    httponly=c.has_nonstandard_attr(_HTTP_ONLY)
                    if hasattr(c, "has_nonstandard_attr")
                    else False,
                    samesite=(
                        c.get_nonstandard_attr("SameSite")
                        if hasattr(c, "get_nonstandard_attr")
                        else None
                    )
                    or "Lax",
                ),
            )
        )

    # 削除系は jar から落ちてしまうので、生ヘッダからも必ず拾う
    raw = resp.headers.get("Set-Cookie")
    if raw:
        for chunk in re.split(r",\s*(?=[^;=]+=)", raw):
            chunk = chunk.strip()
            if not chunk or "=" not in chunk:
                continue
            bits = [b.strip() for b in chunk.split(";")]
            first = bits[0]
            nm, _, vv = first.partition("=")
            nm = nm.strip()
            if not nm or nm in seen:
                continue
            attrs = {}
            for b in bits[1:]:
                k, _, v = b.partition("=")
                attrs[k.strip().lower()] = v.strip()
            expiring = attrs.get("max-age", "") == "0" or (
                attrs.get("expires", "").endswith("1970 00:00:00 GMT")
            )
            if not expiring:
                continue
            seen.add(nm)
            out.append(
                (
                    "Set-Cookie",
                    _cookie_line(
                        _prefix_cookie_name(nm, resp_host),
                        "",
                        "/",
                        max_age=0,
                        secure="secure" in attrs,
                        httponly="httponly" in attrs,
                        samesite=attrs.get("samesite") or "Lax",
                    ),
                )
            )
    return out


def extract_and_store_clearance_from_resp(resp, target_host, fp):
    try:
        found = {}
        for c in _jar_cookies(resp):
            cname = getattr(c, "name", None)
            if cname in ("cf_clearance", "__cf_bm"):
                found[cname] = getattr(c, "value", "")
        raw = resp.headers.get("Set-Cookie")
        if raw:
            for chunk in re.split(r",\s*(?=[^;=]+=)", raw):
                m = re.match(r"(cf_clearance|__cf_bm)=([^;]+)", chunk.strip())
                if m:
                    found[m.group(1)] = m.group(2)
        if found:
            store_clearance(target_host, found, fp, "upstream", BROWSER_CLEARANCE_TTL)
            log.info(
                "captured %d clearance cookie(s) from upstream response for %s",
                len(found),
                target_host,
            )
    except Exception as e:
        log.warning("clearance extraction error: %s", e)


# ============================================================================
# 保護スクリプト
# ============================================================================
_PROTECT_JS = r"""
(function() {
    var _TRACE_DEBUG = false;
    function _trace() {}
    var __CFG = window.__RELAY_CFG || {};
    var _BASE = __CFG.base || '';
    var _DOC_BASE = __CFG.docBase || _BASE;
    var _DISABLE_SW = !!__CFG.disableSw;
    var _IS_CHALLENGE = !!__CFG.isChallenge;
    var _IS_TOP_DOC = !!__CFG.isTopDoc;
    var _POPUP_GUARD = __CFG.popupGuard || 'block';  // off / observe / block
    var _POPUP_SAME_FRAME = !!__CFG.popupSameFrame;
    var _POPUP_BLOCK_VOID = !!__CFG.popupBlockVoid;
    var _POPUP_BLOCK_EXTERNAL = !!__CFG.popupBlockExternal;
    var _POPUP_ALLOW = __CFG.popupAllow || [];
    var _UNI_DIRECT = !!__CFG.uniDirect;
    var _HEARTBEAT_MS = 3000;
    var _PROXY_ORIGIN = '';
    try { _PROXY_ORIGIN = location.origin; } catch(e) {}
    var _isTopFrame = false;
    try { _isTopFrame = (window.top === window); } catch(e) {}
    try { window.__relayBase = _BASE; } catch(e) {}


    try {
        if (window.fetch) {
            fetch('/__relay/ping?top=' + (_isTopFrame ? 1 : 0) +
                  '&b=' + encodeURIComponent(_BASE) +
                  '&p=' + encodeURIComponent(location.pathname) +
                  '&u=' + encodeURIComponent(location.href.slice(0, 170))
            ).catch(function() {});
        }
    } catch(e) {}

    function _toProxy(url) {
        return _toProxyInner(url);
    }

    function _toProxyInner(url) {
        if (!url) return url;
        url = String(url).trim();
        if (!url) return url;
        try { if (window.__relayNoteMedia) window.__relayNoteMedia(url); } catch(e) {}
        // ★ about:blank / file: を素通し '�/go?url=about%3Ablank だと204になる）
        if (url.startsWith('javascript:') || url.startsWith('#') ||
            url.startsWith('data:') || url.startsWith('mailto:') ||
            url.startsWith('tel:') || url.startsWith('blob:') ||
            url.startsWith('ws://') || url.startsWith('wss://') ||
            url.startsWith('about:') || url.startsWith('file:')) return url;
        if (url.startsWith('/__relay/')) return url;
        if (url.indexOf('/go?url=') !== -1) return url;
        try {
            var browserOwned = new URL(url, _BASE);
            if (browserOwned.hostname &&
                browserOwned.hostname.toLowerCase() === 'imasdk.googleapis.com' &&
                browserOwned.pathname.indexOf('/js/sdkloader/') === 0) {
                return url.startsWith('//') ? url : browserOwned.href;
            }
        } catch(e) {}
        try {
            if (/^(https?:)?\/\//i.test(url)) {
                var current = new URL(url, location.href);
                if (current.origin === _PROXY_ORIGIN) {
                    // location.href 基準で組み立てられた絶対URL
                    // (例: new URL('/assets/x.mp3', location.href)) は
                    // パス部分が上流サイトのパス。リレー自身を指す
                    // /go?url=<リレーURL> にすると自己参照で壊れるので、
                    // 上流オリジンに付け替えてから包む。
                    if (current.pathname === '/go' || current.pathname === '/ws' ||
                        current.pathname.indexOf('/__relay/') === 0) return url;
                    var upstream = new URL(
                        current.pathname + current.search + current.hash, _DOC_BASE);
                    return '/go?url=' + encodeURIComponent(upstream.href);
                }
            }
        } catch(e) {}
        if (url.startsWith('http://') || url.startsWith('https://') || url.startsWith('//')) {
            return '/go?url=' + encodeURIComponent(url);
        }
        try {
            var abs = new URL(url, _DOC_BASE).href;
            return '/go?url=' + encodeURIComponent(abs);
        } catch(e) {}
        return url;
    }

    // プロキシURLなら内側の上流URLに戻す
    function _origUrlOf(v) {
        try {
            var u = new URL(v, location.href);
            if (u.origin === _PROXY_ORIGIN && (u.pathname === '/go' || u.pathname === '/ws')) {
                var inner = u.searchParams.get('url');
                if (inner) return inner;
            }
        } catch(e) {}
        return v;
    }


    // ---- [popup-guard] 汎用ポップアップガード ----
    // 方針: 広告やSDKは消さない。塞ぐのは遷移の出口だけ。
    // capture段階（ページ側より先に登録される）で「ユーザーが実際に
    // 押した要素の本来の行き先」を記録し、window.open / クリック直後の
    // トップ遷移がその意図と一致するかで通す/止めるを決める。
    var _pgIntent = null;  // {t, url, host}
    var _pgDown = null;    // mousedown 時点の意図（href すり替え検知用）
    var _pgBlockedCount = 0;
    try { window.__relayPopupBlocked = 0; } catch(e) {}
    try { window.__relayPopupGuardLoaded = 1; } catch(e) {}
    var _pgBaseHost = '';
    try { _pgBaseHost = new URL(_BASE).hostname.toLowerCase(); } catch(e) {}
    function _pgResolve(raw) {
        try {
            var inner = _origUrlOf(String(raw));
            var u = new URL(inner, _BASE);
            if (u.protocol !== 'http:' && u.protocol !== 'https:') return null;
            return u;
        } catch(e) { return null; }
    }
    // 救済判定: 行き先ホストが「そのアンカー以外」の a[href] /
    // form[action] / data-* にも現れるなら、そのサイトの正規の
    // 遷移先とみなす。実測の教訓: この手のサイトは正規の動画遷移
    // 自体をJSの合成クリックで実現しており、合成=広告とは限らない。
    // ただし script/iframe/link の参照先とインラインscript本文は
    // 数えない: 広告SDKのホストは自前のローダscriptや広告iframe
    // から必ず参照されており、実測で広告ランディングがこの救済で
    // すり抜けたため (2026-11-10)。数えるのはリンクとして
    // 書かれた参照だけにする。
    var _pgRefCache = {};
    function _pgReferenced(host, exceptEl) {
        if (!host) return false;
        if (host in _pgRefCache && exceptEl == null) return _pgRefCache[host];
        var found = false;
        try {
            var nodes = document.querySelectorAll('a[href], form[action]');
            for (var i = 0; i < nodes.length; i++) {
                var nd = nodes[i];
                if (exceptEl && nd === exceptEl) continue;
                var v = nd.getAttribute('href') || nd.getAttribute('src') ||
                        nd.getAttribute('action') || '';
                if (v && v.indexOf(host) !== -1) { found = true; break; }
            }
            // 属性に出ない場合の保険: data-* とインラインscriptの本文も見る
            // (この手のサイトは再生URLを JSON や data 属性で抱えるため)
            if (!found) {
                var extra = document.querySelectorAll('[data-url], [data-href], [data-src], [data-link], [data-play]');
                for (var j = 0; j < extra.length; j++) {
                    var ex = extra[j];
                    if (exceptEl && ex === exceptEl) continue;
                    var w = '';
                    try {
                        w = ex.getAttribute('data-url') || ex.getAttribute('data-href') ||
                            ex.getAttribute('data-src') || ex.getAttribute('data-link') ||
                            ex.getAttribute('data-play') || '';
                    } catch(e) {}
                    if (w && w.indexOf(host) !== -1) { found = true; break; }
                }
            }
        } catch(e) {}
        if (exceptEl == null) _pgRefCache[host] = found;
        return found;
    }
    function _pgSameSite(host) {
        if (!host || !_pgBaseHost) return false;
        if (host === _pgBaseHost ||
            host.slice(-(_pgBaseHost.length + 1)) === '.' + _pgBaseHost ||
            _pgBaseHost.slice(-(host.length + 1)) === '.' + host) return true;
        // ミラー族: 数字だけが違うホスト (61 -> 63 等) は同一サイト扱い
        var sk = function(h) { return h.replace(/[0-9]/g, ''); };
        var a = sk(host), b = sk(_pgBaseHost);
        return !!a && a === b && /[a-z]/.test(a) && a.indexOf('.') !== -1;
    }
    // 押した要素が宣言していた遷移先か。解決済みホスト一覧での完全一致を
    // 本命とし、従来の部分一致は scheme の無い素のホスト表記への保険として
    // 残す（部分一致だけだと国際化ドメインで外れるのが v6 の修正点）。
    function _pgDeclares(host) {
        if (!host || !_pgIntent) return false;
        if (_pgIntent.declHosts && _pgIntent.declHosts.indexOf(host) !== -1) return true;
        return !!(_pgIntent.decl && _pgIntent.decl.indexOf(host) !== -1);
    }
    // 直前の実クリック（または mousedown）が void アンカー上だったか。
    // void 起点の外部遷移は、本人が選んだ実リンクではなく onclick に
    // 仕込まれたジャンプ（広告ランダー行き）なので救済・同一フレーム
    // 変換の対象にせず遮断する。
    function _pgVoidClick() {
        if (!_POPUP_BLOCK_VOID) return false;
        if (_pgIntent && _pgIntent.voidA) return true;
        if (_pgDown && _pgDown.voidA) return true;
        return false;
    }
    // 新規タブではなく実行中フレーム（preview の iframe 等）の中で遷移
    // する。location.href の setter 側にある _pgBlocksNav は、救済経由の
    // 許可（rescue/gesture）だと行き先を遮断し得るので、変換した遷移
    // 1回分だけ素通りさせるフラグを立てる。
    var _pgSameFrameBypass = false;
    function _pgSameFrameGo(rawUrl, kind) {
        try {
            _pgSend(kind, rawUrl);
            _pgSameFrameBypass = true;
            location.href = _toProxy(rawUrl);
            return true;
        } catch(e) { _pgSameFrameBypass = false; return false; }
    }
    function _pgRecord(ev) {
        try {
            // JSが生成したイベントは「ユーザーの意図」ではないので記録しない。
            // (合成クリックで intent を広告URLに上書きされるのを防ぐ)
            if (ev && ('isTrusted' in ev) && !ev.isTrusted) return;
            var el = ev && ev.target;
            var a = (el && el.closest) ? el.closest('a[href]') : null;
            var url = null;
            if (a) {
                var href = (a.getAttribute('href') || '').trim();
                if (href && href.charAt(0) !== '#' &&
                    href.indexOf('javascript:') !== 0) {
                    var u = _pgResolve(a.href);
                    if (u) url = u.href;
                }
            }
            // クリックした要素自身(とその親)が宣言している遷移先も記録する。
            // 例: href="javascript:void(0)" onclick="openPage('https://…')"
            // のように、実リンクが onclick 側に書かれている項目が実在する。
            // その項目を本人が押したなら、そこに書かれたホストへの遷移は
            // 「強制」ではなく本人の意図として扱う。
            var decl = '';
            try {
                var starts = [el];
                if (a && a !== el) starts.push(a);
                for (var si = 0; si < starts.length; si++) {
                    var cur = starts[si];
                    for (var depth = 0; cur && depth < 6; depth++) {
                        if (cur.getAttribute) {
                            var attrs = ['onclick', 'href', 'data-url', 'data-href',
                                         'data-src', 'data-link', 'data-play', 'data-target'];
                            for (var ai = 0; ai < attrs.length; ai++) {
                                var av = cur.getAttribute(attrs[ai]);
                                if (av) decl += ' ' + av;
                            }
                        }
                        cur = cur.parentElement;
                    }
                }
            } catch(e) {}
            // 宣言テキスト中の URL を実際に解決し、ホスト一覧にする。
            // 従来の「宣言テキストにホスト文字列が含まれるか」という
            // 部分一致は、国際化ドメインで必ず外れる: URL パーサの返す
            // hostname は punycode（xn--…）だが、onclick の原文は
            // 生の漢字等のままなので一致しない（2026-11-10 実測で
            // indexOf = -1 を確認）。%エンコードされた宣言にも備えて
            // デコードした文字列からも抽出する。
            var declHosts = [];
            try {
                var _declTexts = [decl];
                try {
                    var _dec = decodeURIComponent(decl);
                    if (_dec !== decl) _declTexts.push(_dec);
                } catch(e) {}
                for (var ti = 0; ti < _declTexts.length; ti++) {
                    var _dm = _declTexts[ti].match(/(?:https?:)?\/\/[^\s'"<>\\)]+/g) || [];
                    for (var di = 0; di < _dm.length; di++) {
                        var _du = _pgResolve(_dm[di]);
                        if (!_du) continue;
                        var _dh = _du.hostname.toLowerCase();
                        if (_dh && declHosts.indexOf(_dh) === -1) declHosts.push(_dh);
                    }
                }
            } catch(e) {}
            _pgIntent = {
                t: Date.now(),
                x: (ev && typeof ev.clientX === 'number') ? ev.clientX : null,
                y: (ev && typeof ev.clientY === 'number') ? ev.clientY : null,
                el: el || null,
                anchor: a || null,
                url: url,
                host: url ? _pgResolve(url).hostname.toLowerCase() : null,
                decl: decl.toLowerCase().slice(0, 2000),
                declHosts: declHosts,
                // アンカーはあるのに実URLが無い = void アンカー起点
                voidA: !!(a && !url),
                consumed: false
            };
            if (ev && ev.type === 'click') {
                var dbg = 'tag=' + String((el && el.tagName) || '?').toLowerCase();
                try { dbg += ' class=' + String((el && el.className) || '').slice(0, 40); } catch(e) {}
                dbg += ' anchor=' + (a ? ((a.getAttribute('href') || '').slice(0, 30)) : 'none');
                dbg += ' decl=' + (_pgIntent.decl ? _pgIntent.decl.slice(0, 120) : 'none');
                dbg += ' dhost=' + (declHosts.length ? declHosts.join(',').slice(0, 60) : 'none');
                _pgSend('click', dbg);
            }
            if (ev && ev.type === 'mousedown') _pgDown = _pgIntent;
        } catch(e) {}
    }
    try {
        window.addEventListener('mousedown', _pgRecord, true);
        window.addEventListener('click', _pgRecord, true);
    } catch(e) {}
    // 戻り値: 'allow' = 通す / 'block' = 意図と不一致（observe時は記録のみ）
    function _pgDecision(rawUrl) {
        if (_POPUP_GUARD === 'off') return 'allow';
        if (rawUrl === undefined || rawUrl === null || rawUrl === '') return 'allow';
        var s = String(rawUrl).trim();
        if (!s || s === 'about:blank' || s.indexOf('about:') === 0 ||
            s.indexOf('blob:') === 0 || s.indexOf('data:') === 0 ||
            s.indexOf('javascript:') === 0) return 'allow';
        var u = _pgResolve(s);
        if (!u) return 'allow';
        var host = u.hostname.toLowerCase();
        if (_POPUP_ALLOW.indexOf(host) !== -1) return 'allow';
        if (_pgSameSite(host)) return 'allow';
        // リレー自身のエンドポイント（/__relay/find 等）は内部遷移
        try {
            if (u.origin === _PROXY_ORIGIN &&
                u.pathname.indexOf('/__relay/') === 0) return 'allow';
        } catch(e) {}
        // v9: 外部ホスト行きは、宣言・救済の形式を問わず一律遮断する
        // （対象サイトの正常遷移は同一サイト内で完結するため）。
        if (_POPUP_BLOCK_EXTERNAL) {
            _pgSend('external-block', s);
            return 'block';
        }
        var fresh = _pgIntent && (Date.now() - _pgIntent.t < 1500);
        var verdict = 'allow';
        if (fresh && _pgIntent.url) {
            verdict = (host === _pgIntent.host) ? 'allow' : 'block';
        } else if (fresh && !_pgIntent.url) {
            verdict = 'block';  // リンクでない所のクリックで外部を開く = 横取り候補
        } else if (!fresh) {
            verdict = 'block';  // 実クリック無しの外部ポップアップ
        }
        if (verdict === 'block' && _pgVoidClick()) {
            _pgSend('void-block', rawUrl);
            return verdict;
        }
        if (verdict === 'block' && _pgDeclares(host)) {
            _pgSend('open-declared', rawUrl);
            return 'allow';
        }
        if (verdict === 'block' && _pgReferenced(host, null)) {
            _pgSend('open-rescue', rawUrl);
            return 'allow';
        }
        if (verdict === 'block' && _pgGesture()) {
            _pgSend('open-gesture', rawUrl);
            return 'allow';
        }
        return verdict;
    }
    // クリック1回につき1回だけの救済: 行き先を持たない要素への
    // 実クリックから2.5秒以内に起きる最初の外部遷移は、そのクリックに
    // (SDKが計測ビーコンを挟んで遅れて発射するケースに合わせた窓)
    // 対するサイト側の応答(項目の実処理)とみなして1回だけ通す。
    // 実リンクを持つ要素のクリックに便乗する二重発射(本来の遷移+広告)は
    // intent.url があるので対象外で、従来通り遮断される。
    function _pgGesture() {
        if (_pgVoidClick()) return false;  // void 起点では救済しない
        if (!_pgIntent || _pgIntent.consumed) return false;
        if (Date.now() - _pgIntent.t >= 2500) return false;
        if (_pgIntent.url) return false;
        _pgIntent.consumed = true;
        return true;
    }
    function _pgDummy(name) {
        var noop = function() {};
        var w = {
            closed: false, name: name || '', opener: window, length: 0,
            focus: noop, blur: noop, print: noop, alert: noop,
            postMessage: noop, moveTo: noop, resizeTo: noop,
            setTimeout: function(fn, ms) { return setTimeout(fn, ms); },
            clearTimeout: function(id) { clearTimeout(id); },
            location: { href: 'about:blank', assign: noop, replace: noop, reload: noop },
            document: {
                readyState: 'complete', title: '',
                write: noop, writeln: noop, open: noop, close: noop,
                body: null, documentElement: null
            }
        };
        w.close = function() { w.closed = true; };
        w.window = w; w.self = w; w.parent = w; w.top = w;
        return w;
    }
    var _pgLogSent = 0;
    function _pgSend(kind, rawUrl, info) {
        try { console.log('[popup-guard]', kind, String(rawUrl).slice(0, 120)); } catch(e) {}
        if (_pgLogSent >= 60) return;
        _pgLogSent++;
        try {
            fetch('/__relay/popup_log', {
                method: 'POST',
                headers: {'Content-Type': 'application/json'},
                body: JSON.stringify({
                    kind: kind, mode: _POPUP_GUARD,
                    url: String(rawUrl).slice(0, 200),
                    page: String(_BASE).slice(0, 200),
                    info: info ? String(info).slice(0, 160) : '',
                    top: _isTopFrame ? 1 : 0
                }),
                keepalive: true
            }).catch(function() {});
        } catch(e) {}
    }
    // 遮断ログに「その時点で記録されていたクリック意図」の要約を
    // 添える。intent=none ならクリックは別ドキュメントで起きた、
    // intent_host ありなら実リンク付きクリックへの便乗、age が
    // 大きければ発射までの遅延が原因、と1行で切り分けられる。
    function _pgIntentInfo() {
        if (!_pgIntent) return 'intent=none';
        return 'intent_age=' + (Date.now() - _pgIntent.t) + 'ms' +
            ' intent_host=' + (_pgIntent.host || 'none') +
            ' decl=' + (_pgIntent.decl ? 'y' : 'n') +
            ' consumed=' + (_pgIntent.consumed ? '1' : '0');
    }
    function _pgNote(kind, rawUrl) {
        _pgBlockedCount++;
        try { window.__relayPopupBlocked = _pgBlockedCount; } catch(e) {}
        _trace('popup-guard:' + _POPUP_GUARD, kind + ' ' + String(rawUrl).slice(0, 160));
        _pgSend(kind, rawUrl, _pgIntentInfo());
    }
    function _pgB64Url(text) {
        try {
            return btoa(unescape(encodeURIComponent(text)))
                .replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
        } catch(e) { return ''; }
    }
    var _PG_DETAIL_RE = /\/(?:voddetail\/\d+|vod\/detail\/id\/\d+)/i;
    function _pgDirectUrl(innerUrl) {
        // 詳細ページ行きを、詳細を飛ばして再生へ直行する経路へ替える
        if (!_UNI_DIRECT || !innerUrl) return '';
        try {
            var u = _pgResolve(innerUrl);
            if (!u || !_PG_DETAIL_RE.test(u.pathname || '')) return '';
            var enc = _pgB64Url(u.href);
            return enc ? '/__relay/u_direct?u=' + encodeURIComponent(enc) : '';
        } catch(e) { return ''; }
    }
    // ---- 外部遷移ブロック後の「正しい遷移先」への寄せ ----
    // 広告アンカー自体がカードを覆っている / カードの行き先が外部に
    // 差し替わっている場合、止めるだけでは動画に辿り着けない。
    // 同じカード内の本物リンク (voddetail / vodplay / vod/play) が
    // あればそこへ、無ければカードのタイトルから詳細を解決する
    // /__relay/find へ寄せる。特定できないときは何もしない
    // (元のページに留まる / サーバ側ブロック画面)。
    var _PG_VOD_LINK_RE = /\/(?:voddetail\/\d+|vodplay\/\d+-\d+-\d+|vod\/play\/id\/\d+|vod\/detail\/id\/\d+)/i;
    function _pgCardLabel(root) {
        try {
            var img = root.querySelector ? root.querySelector('img') : null;
            var label = '';
            if (img) {
                label = (img.getAttribute('alt') || img.getAttribute('title') ||
                         img.getAttribute('data-alt') || img.getAttribute('data-title') || '').trim();
            }
            if (!label && root.getAttribute) {
                label = (root.getAttribute('title') || root.getAttribute('data-title') || '').trim();
            }
            if (!label && root.querySelector) {
                var h = root.querySelector('h1, h2, h3, h4, .title, [class*="title"], [class*="name"]');
                if (h) label = (h.textContent || '').trim();
            }
            if (!label && img && root.textContent &&
                root.querySelectorAll && root.querySelectorAll('img').length === 1) {
                // サムネ付きカードの本文先頭行をタイトル候補にする
                var lines = String(root.textContent).split(/\n+/);
                for (var li = 0; li < lines.length; li++) {
                    var line = lines[li].replace(/\s+/g, ' ').trim();
                    if (line.length >= 4 && line.length <= 100 &&
                        !/^(再生|詳細|広告|pr|hd|更新|\d+)$/i.test(line)) {
                        label = line;
                        break;
                    }
                }
            }
            label = label.replace(/\s+/g, ' ').trim();
            if (label.length < 4 || label.length > 100) return '';
            if (/^(広告|pr|banner|click|ad)$/i.test(label)) return '';
            // セクション見出し (例: 视频一区更多) を作品タイトルと誤認しない
            if (label.length <= 12 &&
                /(更多|视频|推荐|热门|最新|分类|专区|一区|二区|三区|四区|五区|首页|登录|注册|搜索|排行榜|专题|更新)/.test(label)) {
                return '';
            }
            return label;
        } catch(e) { return ''; }
    }
    function _pgMaccmsLike(container) {
        try {
            var bp = '';
            try { bp = new URL(_BASE).pathname || ''; } catch(e) {}
            if (/\/(?:vod|voddetail|vodplay|chu)(?:\/|$)/i.test(bp)) return true;
            if (bp.indexOf('index.php') !== -1) return true;
            if (container && container.className &&
                String(container.className).indexOf('item-box') !== -1) return true;
            return !!document.querySelector(
                'a[href*="voddetail"], a[href*="vodplay"], a[href*="vod%2Fplay"]');
        } catch(e) { return false; }
    }
    function _pgRecoverTarget(starts, blockedA) {
        try {
            // 本物の実リンクを押していたなら、それが正しい遷移先
            if (_pgIntent && _pgIntent.url) {
                var iu = _pgResolve(_pgIntent.url);
                if (iu && _pgSameSite(iu.hostname.toLowerCase())) {
                    return _pgDirectUrl(_pgIntent.url) || _pgIntent.url;
                }
            }
            var onDetail = /\/voddetail\//i.test(_BASE || '');
            var label = '';
            var labelRoot = null;
            for (var si = 0; si < starts.length; si++) {
                var cur = starts[si];
                for (var depth = 0; cur && depth < 7; depth++) {
                    var tag = String(cur.tagName || '').toLowerCase();
                    if (tag === 'body' || tag === 'html') break;
                    if (cur.querySelectorAll) {
                        var anchors = cur.querySelectorAll('a[href]');
                        if (!label && anchors.length <= 12) {
                            var lb0 = _pgCardLabel(cur);
                            if (lb0 && cur.querySelector && cur.querySelector('img')) {
                                label = lb0; labelRoot = cur;
                            }
                        }
                        if (anchors.length > 12) {
                            // 広すぎる容器では、タイトルが一致する詳細リンクだけ拾う
                            if (label) {
                                for (var bi = 0; bi < anchors.length; bi++) {
                                    var bc = anchors[bi];
                                    if (blockedA && bc === blockedA) continue;
                                    var bu = _pgResolve(bc.href);
                                    if (!bu || !_pgSameSite(bu.hostname.toLowerCase())) continue;
                                    if (!_PG_VOD_LINK_RE.test(bu.pathname || '')) continue;
                                    var bimg = bc.querySelector ? bc.querySelector('img') : null;
                                    var btext = ((bc.textContent || '') + ' ' +
                                        (bimg ? (bimg.getAttribute('alt') || '') : '')).trim();
                                    if (btext && (btext.indexOf(label) !== -1 ||
                                                  label.indexOf(btext) !== -1)) {
                                        return _pgDirectUrl(bc.href) || bc.href;
                                    }
                                }
                            }
                            break;
                        }
                        var detail = '', play = '', find = '';
                        for (var ai = 0; ai < anchors.length; ai++) {
                            var cand = anchors[ai];
                            if (blockedA && cand === blockedA) continue;
                            var raw = cand.getAttribute('href') || '';
                            if (raw.indexOf('/__relay/find') === 0) { find = raw; continue; }
                            var cu = _pgResolve(cand.href);
                            if (!cu || !_pgSameSite(cu.hostname.toLowerCase())) continue;
                            if (!_PG_VOD_LINK_RE.test(cu.pathname || '')) continue;
                            if (/\/(?:vodplay|vod\/play)\//i.test(cu.pathname)) play = play || cand.href;
                            else detail = detail || cand.href;
                        }
                        var hit = onDetail ? (play || detail) : (detail || play);
                        if (hit) return _pgDirectUrl(hit) || hit;
                        if (find) return find;
                        if (!label) {
                            var lb = _pgCardLabel(cur);
                            if (lb && cur.querySelector && cur.querySelector('img')) {
                                label = lb; labelRoot = cur;
                            }
                        }
                    }
                    cur = cur.parentElement;
                }
            }
            if (label && _pgMaccmsLike(labelRoot)) {
                var origin = '';
                try { origin = new URL(_BASE).origin; } catch(e) {}
                if (origin) {
                    return '/__relay/find?wd=' + encodeURIComponent(label) +
                        '&o=' + encodeURIComponent(origin);
                }
            }
        } catch(e) {}
        return '';
    }
    function _pgGoRecover(url, kind) {
        if (!url) return false;
        if (_pgIntent) {
            if (_pgIntent.recovered) return false;
            _pgIntent.recovered = true;
        }
        return _pgSameFrameGo(url, kind);
    }
    function _pgScheduleRecover(kind) {
        // window.open / location の便乗を止めた場合、本来のクリックが
        // そのまま進むことがある。少し待って、まだ同じ文書にいる
        // ときだけ正しい遷移先へ寄せる (二重遷移を避ける)。
        try {
            if (!_pgIntent || _pgIntent.recovered) return;
            if (Date.now() - _pgIntent.t > 15000) return;
            var starts = [_pgIntent.el, _pgIntent.anchor];
            try {
                if (document.elementsFromPoint && _pgIntent.x !== null) {
                    var stack = document.elementsFromPoint(_pgIntent.x, _pgIntent.y) || [];
                    for (var ei = 0; ei < stack.length && ei < 6; ei++) {
                        starts.push(stack[ei]);
                    }
                }
            } catch(e) {}
            setTimeout(function() {
                try {
                    var url = _pgRecoverTarget(starts, null);
                    if (url) _pgGoRecover(url, kind);
                } catch(e) {}
            }, 30);
        } catch(e) {}
    }
    // about:blank を開いてから中身の window の location を差し替える
    // 手口への対策。blank の時点では行き先が分からないので、実windowは
    // 返さず「遅延window」を返し、最初の実URLへの遷移で改めて照合する。
    function _pgDeferred(name, features, realOpen) {
        var real = null;
        var w = _pgDummy(name);
        function nav(v) {
            if (v === undefined || v === null || v === '' ||
                String(v).indexOf('about:') === 0) return;
            if (_pgDecision(v) !== 'allow') { _pgNote('deferred-nav', v); return; }
            // 遅延window経由の許可遷移も、クリック起点ならフレーム内へ
            if (_POPUP_SAME_FRAME && _POPUP_GUARD === 'block' &&
                _pgIntent && (Date.now() - _pgIntent.t < 3000) &&
                _pgSameFrameGo(v, 'open-sameframe')) return;
            _pgSend('deferred-open', v);
            try {
                if (!real) real = realOpen.call(window, _toProxy(v), name, features);
                else real.location.href = _toProxy(v);
            } catch(e) {}
        }
        var loc = {
            assign: function(v) { nav(v); },
            replace: function(v) { nav(v); },
            reload: function() {}
        };
        try {
            Object.defineProperty(loc, 'href', {
                get: function() { return real ? String(real.location.href) : 'about:blank'; },
                set: function(v) { nav(v); }
            });
            Object.defineProperty(w, 'location', {
                get: function() { return real ? real.location : loc; },
                set: function(v) { nav(v); }
            });
        } catch(e) { w.location = loc; }
        w.close = function() {
            w.closed = true;
            try { if (real) real.close(); } catch(e) {}
        };
        return w;
    }
    try {
        var _realOpen = window.open;
        if (typeof _realOpen === 'function') {
            _pgSend('loaded', _BASE);
            window.open = function(url, name, features) {
                var blank = (url === undefined || url === null || url === '' ||
                             String(url).indexOf('about:') === 0);
                if (_pgDecision(url) === 'allow') {
                    // クリック起点で許可された window.open は新規タブにせず
                    // フレーム内遷移へ変換する（呼び出し側にはダミーを返す）
                    if (!blank && _POPUP_SAME_FRAME && _POPUP_GUARD === 'block' &&
                        _pgIntent && (Date.now() - _pgIntent.t < 3000) &&
                        _pgSameFrameGo(url, 'open-sameframe')) {
                        return _pgDummy(name);
                    }
                    if (!blank) {
                        var uu = _pgResolve(url);
                        if (uu && !_pgSameSite(uu.hostname.toLowerCase()) &&
                            _POPUP_ALLOW.indexOf(uu.hostname.toLowerCase()) === -1) {
                            _pgSend('open-allow', url);
                        }
                    }
                    if (blank && _POPUP_GUARD === 'block') {
                        _pgSend('open-blank-deferred', url || '');
                        return _pgDeferred(name, features, _realOpen);
                    }
                    return _realOpen.apply(window, arguments);
                }
                _pgNote('open', url);
                if (_POPUP_GUARD === 'observe') {
                    return _realOpen.apply(window, arguments);
                }
                _pgScheduleRecover('open-recover');
                return _pgDummy(name);
            };
            try { window.__relayPopupGuard = _POPUP_GUARD; } catch(e) {}
        }
    } catch(e) {}
    // window.open を使わない遷移への対策:
    // SDK が a要素を合成クリックする経路と、mousedown→click の間に
    // href をすり替える経路��� window.open を通らないので、click の
    // capture 段階でアンカー自体を照合する。
    function _pgAnchorGuard(ev) {
        try {
            if (_POPUP_GUARD === 'off') return;
            var el = ev && ev.target;
            var a = (el && el.closest) ? el.closest('a[href]') : null;
            if (!a) return;
            var tgt = (a.getAttribute('target') || '').toLowerCase();
            var u = _pgResolve(a.href);
            if (!u) return;
            var host = u.hostname.toLowerCase();
            // リレー自身のエンドポイント（/__relay/find 等）は素通り
            try {
                if (u.origin === _PROXY_ORIGIN &&
                    u.pathname.indexOf('/__relay/') === 0) return;
            } catch(e) {}
            if (_POPUP_ALLOW.indexOf(host) !== -1 || _pgSameSite(host)) {
                // 詳細ページ行きの実クリックは、詳細を飛ばして再生へ直行
                // (サーバ側で詳細を先読みして最初の再生リンクを取る)。
                // 修飾キー付きクリックは詳細を開く逃げ道として素通し。
                if (_UNI_DIRECT && ev.isTrusted && !ev.ctrlKey && !ev.metaKey &&
                    !ev.shiftKey && !ev.altKey) {
                    var direct = _pgDirectUrl(u.href);
                    if (direct) {
                        ev.preventDefault();
                        ev.stopPropagation();
                        ev.stopImmediatePropagation();
                        _pgSameFrameGo(direct, 'detail-direct');
                        return;
                    }
                }
                // 許可ホスト/同一サイトでも _blank のままだと実タブが開く
                // ので、同一フレーム変換が有効ならそちらへ寄せる
                if (tgt === '_blank' && _POPUP_SAME_FRAME && _POPUP_GUARD === 'block') {
                    ev.preventDefault();
                    ev.stopPropagation();
                    ev.stopImmediatePropagation();
                    _pgSameFrameGo(a.href, 'anchor-sameframe');
                }
                return;
            }
            // ここから先は外部ホスト行きのアンカー。
            // v9: 有効時は target の有無や実リンク/void の形式を問わず
            // 遮断する（下部バナー・推荐グリッド・画像オーバーレイ等の
            // 広告遷移は全部ここに落ちる）。画面は現在のページに留まる。
            if (_POPUP_BLOCK_EXTERNAL) {
                _pgNote('external-block', a.href);
                if (_POPUP_GUARD === 'block') {
                    ev.preventDefault();
                    ev.stopPropagation();
                    ev.stopImmediatePropagation();
                    // カードを覆う広告なら、下にある本物カードも探す
                    var starts = [];
                    if (!ev.isTrusted && _pgIntent && _pgIntent.el) {
                        starts.push(_pgIntent.el);
                    }
                    starts.push(el, a);
                    try {
                        if (document.elementsFromPoint &&
                            typeof ev.clientX === 'number') {
                            var stack = document.elementsFromPoint(ev.clientX, ev.clientY) || [];
                            for (var ei = 0; ei < stack.length && ei < 6; ei++) {
                                if (stack[ei] !== el && stack[ei] !== a) {
                                    starts.push(stack[ei]);
                                }
                            }
                        }
                    } catch(e) {}
                    var rec = _pgRecoverTarget(starts, a);
                    if (rec) _pgGoRecover(rec, 'anchor-recover');
                }
                return;
            }
            if (tgt !== '_blank') return;
            var why = null;
            if (!ev.isTrusted) {
                why = 'synthetic-anchor';  // JSが生成したクリック = 本人の操作ではない
            } else if (_pgDown && (Date.now() - _pgDown.t < 2000)) {
                if (_pgDown.url && _pgDown.host !== host) why = 'href-swap';
                else if (!_pgDown.url) why = 'href-filled';
            }
            var _allowKind = null;
            if (!why) _allowKind = 'anchor-allow';  // mousedown時と同じ外部リンクを本人が押した = 正規
            else if (!_pgVoidClick() && _pgIntent &&
                (Date.now() - _pgIntent.t < 3000) &&
                _pgDeclares(host)) _allowKind = 'anchor-declared';
            else if (!_pgVoidClick() && _pgReferenced(host, a)) _allowKind = 'anchor-rescue';
            else if (_pgGesture()) _allowKind = 'anchor-gesture';
            if (_allowKind) {
                // 通す先が新規タブ（target=_blank）だと、preview のような
                // 埋め込み表示では実タブが開いて画面が変わらない。許可した
                // 遷移に限って、フレーム内遷移へ変換する（遮断対象の広告
                // 遷移をフレーム内で開く用途には使わない）。
                if (_POPUP_SAME_FRAME && _POPUP_GUARD === 'block') {
                    ev.preventDefault();
                    ev.stopPropagation();
                    ev.stopImmediatePropagation();
                    _pgSameFrameGo(a.href, 'anchor-sameframe');
                } else {
                    _pgSend(_allowKind, a.href);
                }
                return;
            }
            if (_pgVoidClick()) _pgSend('anchor-void-block', a.href);
            _pgNote(why, a.href);
            if (_POPUP_GUARD === 'block') {
                ev.preventDefault();
                ev.stopImmediatePropagation();
            }
        } catch(e) {}
    }
    try { window.addEventListener('click', _pgAnchorGuard, true); } catch(e) {}
    // リンクでないカード (div) のクリックに広告遷移だけが仕込まれて
    // いると、ブロック後に何も起きず「押しても動かない」になる。
    // 実クリック後しばらく遷移が起きなければ、押したカードから
    // 正しい遷移先を特定して直接動画へ寄せる。
    var _pgClickFallbackTimer = null;
    try {
        window.addEventListener('click', function(ev) {
            try {
                if (_POPUP_GUARD !== 'block' || !ev.isTrusted) return;
                if (ev.ctrlKey || ev.metaKey || ev.shiftKey || ev.altKey) return;
                var el = ev.target;
                if (!el || !el.closest) return;
                if (el.closest('a[href], button, input, select, textarea, label, form, header, nav, footer')) return;
                var starts = [el];
                try {
                    if (document.elementsFromPoint &&
                        typeof ev.clientX === 'number') {
                        var stack = document.elementsFromPoint(ev.clientX, ev.clientY) || [];
                        for (var ei = 0; ei < stack.length && ei < 6; ei++) {
                            starts.push(stack[ei]);
                        }
                    }
                } catch(e) {}
                var target = _pgRecoverTarget(starts, null);
                if (!target) {
                    _pgSend('click-recover-none', String(el.tagName || '?').toLowerCase());
                    return;
                }
                var intent = _pgIntent;
                var hrefAtClick = String(location.href);
                if (_pgClickFallbackTimer) clearTimeout(_pgClickFallbackTimer);
                _pgClickFallbackTimer = setTimeout(function() {
                    try {
                        if (String(location.href) !== hrefAtClick) return;
                        if (intent && intent.recovered) return;
                        if (_pgIntent !== intent) return;
                        _pgGoRecover(target, 'click-recover');
                    } catch(e) {}
                }, 700);
            } catch(e) {}
        }, true);
    } catch(e) {}
    // form の合成 submit（target=_blank）も同じ扱いにする
    try {
        window.addEventListener('submit', function(ev) {
            try {
                if (_POPUP_GUARD === 'off' || ev.isTrusted) return;
                var f = ev.target;
                if (!f || (f.target || '').toLowerCase() !== '_blank') return;
                var u = _pgResolve(f.action || '');
                if (!u || _pgSameSite(u.hostname.toLowerCase())) return;
                _pgNote('synthetic-form', f.action);
                if (_POPUP_GUARD === 'block') ev.preventDefault();
            } catch(e) {}
        }, true);
    } catch(e) {}

    // クリック直後のトップ遷移だけを照合する（通常のリダイレクトや
    // ログイン後の遷移は intent が古いので対象にならない）。
    function _pgBlocksNav(rawUrl) {
        if (_POPUP_GUARD === 'off') return false;
        if (_pgSameFrameBypass) { _pgSameFrameBypass = false; return false; }
        var u = _pgResolve(rawUrl);
        if (!u) return false;
        var host = u.hostname.toLowerCase();
        if (_POPUP_ALLOW.indexOf(host) !== -1) return false;
        if (_pgSameSite(host)) return false;
        try {
            if (u.origin === _PROXY_ORIGIN &&
                u.pathname.indexOf('/__relay/') === 0) return false;
        } catch(e) {}
        // 外部遮断が有効なら、クリックからの経過時間や意図記録の有無に
        // 関係なく外部への location 遷移を止める。従来はクリック後
        // 1.5秒を過ぎた遅延ジャンプや、意図が記録されなかった遷移
        // (iframe 起点・タイマー等) がすり抜けていた。
        // アンカー / window.open の外部遮断と方針を揃える。
        if (_POPUP_BLOCK_EXTERNAL && _POPUP_GUARD === 'block') {
            _pgNote('nav-external-block', rawUrl);
            _pgScheduleRecover('nav-recover');
            return true;
        }
        var fresh = _pgIntent && (Date.now() - _pgIntent.t < 1500);
        if (!fresh) return false;
        // 押 ��た要素自身が宣言していた行き先は遮断対象にしない。
        // ただし void 起点の外部ジャンプは広告遷移として除外する
        // （v8: void+onclick 型は location 経由でも通さない）。
        if (!_POPUP_BLOCK_EXTERNAL && !_pgVoidClick() && _pgDeclares(host)) return false;
        var blocked = _pgIntent.url ? (host !== _pgIntent.host) : true;
        if (blocked) _pgNote('nav', rawUrl);
        return blocked && _POPUP_GUARD === 'block';
    }
    // ---- [popup-guard] ここまで ----

    function _toOriginalHistoryUrl(url) {
        if (!url) return url;
        var raw = String(url).trim();
        if (!raw) return raw;
        try {
            var abs = new URL(raw, location.href);
            var proxied = abs.pathname === '/go' || abs.pathname === '/ws' ||
                abs.pathname.indexOf('/__relay/') === 0;
            if (proxied) {
                if (abs.origin === _PROXY_ORIGIN) {
                    return abs.pathname + abs.search + abs.hash;
                }
                var inner = abs.searchParams.get('url');
                if (inner) return '/go?url=' + encodeURIComponent(inner) + (abs.hash || '');
                return abs.href;
            }
        } catch(e) {}
        try {
            return '/go?url=' + encodeURIComponent(new URL(raw, _BASE).href);
        } catch(e) {}
        return _toProxy(raw);
    }

    // ★ CF の replaceState("/?__cf_chl_rt_tk=...") は ?url= を消し飛ばす。
    //   トップフレーム判定でガードすると iframe 内で無効化されるので常時張る。
    try {
        var _push = history.pushState;
        history.pushState = function(s, t, url) {
            _push.call(this, s, t, url ? _toOriginalHistoryUrl(url) : url);
        };
        var _rep = history.replaceState;
        history.replaceState = function(s, t, url) {
            _rep.call(this, s, t, url ? _toOriginalHistoryUrl(url) : url);
        };
    } catch(e) {}
    try {
        var _initialOriginal = new URL(_BASE);
        history.replaceState(
            history.state, document.title,
            '/go?url=' + encodeURIComponent(_initialOriginal.href)
        );
    } catch(e) {}

    // ---- Location ----
    // window.location の href は unforgeable（configurable:false）なので
    // インスタンス側の defineProperty は必ず失敗する。成功可否で判定して
    // 失敗時のみ prototype にフォールバックする。
    function _patchHref(target) {
        try {
            var d = Object.getOwnPropertyDescriptor(target, 'href');
            if (!d || !d.get || !d.set) return false;
            Object.defineProperty(target, 'href', {
                configurable: true,
                enumerable: d.enumerable,
                get: d.get,
                set: function(v) {
                    try { if (window.__relayBlockNav && window.__relayBlockNav()) return; } catch(e) {}
                    try { if (_pgBlocksNav(v)) return; } catch(e) {}
                    d.set.call(this, _toProxy(v));
                }
            });
            return true;
        } catch(e) { return false; }
    }
    function _patchNavFn(target, name) {
        try {
            var original = target[name];
            if (typeof original !== 'function' || original.__relayWrapped) return;
            var wrapped = function(url) { try { if (_pgBlocksNav(url)) return; } catch(e) {} return original.call(this, _toProxy(url)); };
            wrapped.__relayWrapped = true;
            target[name] = wrapped;
        } catch(e) {}
    }
    if (!_patchHref(window.location)) _patchHref(Location.prototype);
    ['assign', 'replace'].forEach(function(name) {
        _patchNavFn(window.location, name);
        try {
            if (!window.location[name] || !window.location[name].__relayWrapped) {
                _patchNavFn(Location.prototype, name);
            }
        } catch(e) {}
    });

    function _origLocation() {
        try {
            var raw = Object.getOwnPropertyDescriptor(window.location, 'href');
            if (!raw || !raw.get) {
                raw = Object.getOwnPropertyDescriptor(Location.prototype, 'href');
            }
            var href = raw && raw.get
                ? raw.get.call(window.location)
                : String(window.location);
            var u = new URL(href, _PROXY_ORIGIN);
            if ((u.pathname === '/go' || u.pathname === '/ws') && u.searchParams.get('url')) {
                return new URL(u.searchParams.get('url'), _BASE);
            }
        } catch(e) {}
        return null;
    }
    ['pathname', 'search', 'hash'].forEach(function(prop) {
        try {
            var d = Object.getOwnPropertyDescriptor(window.location, prop);
            if (!d || !d.get) return;
            Object.defineProperty(window.location, prop, {
                configurable: d.configurable,
                enumerable: d.enumerable,
                get: function() {
                    var o = _origLocation();
                    return o ? o[prop] : d.get.call(window.location);
                }
            });
        } catch(e) {}
    });
    ['origin', 'host', 'hostname', 'protocol'].forEach(function(prop) {
        try {
            var d = Object.getOwnPropertyDescriptor(window.location, prop);
            if (!d || !d.get) return;
            Object.defineProperty(window.location, prop, {
                configurable: d.configurable,
                enumerable: d.enumerable,
                get: function() {
                    var o = _origLocation();
                    if (!o) return d.get.call(window.location);
                    if (prop === 'protocol') return o.protocol;
                    if (prop === 'host') return o.host;
                    if (prop === 'hostname') return o.hostname;
                    return o.origin;
                }
            });
        } catch(e) {}
    });
    try {
        var _urlDesc = Object.getOwnPropertyDescriptor(Document.prototype, 'URL');
        if (_urlDesc && _urlDesc.get) {
            Object.defineProperty(document, 'URL', {
                configurable: true,
                get: function() {
                    var o = _origLocation();
                    return o ? o.href : _urlDesc.get.call(document);
                }
            });
        }
    } catch(e) {}
    try {
        var _targetOriginStr = '';
        try { _targetOriginStr = new URL(_BASE).origin; } catch(e) {}
        if (_targetOriginStr) {
            try {
                Object.defineProperty(window, 'origin', {
                    configurable: true,
                    enumerable: true,
                    get: function() { return _targetOriginStr; }
                });
            } catch(e) {}
            try {
                Object.defineProperty(document, 'domain', {
                    configurable: true,
                    enumerable: true,
                    get: function() {
                        try { return new URL(_BASE).hostname; } catch(e) { return location.hostname; }
                    },
                    set: function(v) {}
                });
            } catch(e) {}
        }
    } catch(e) {}

    // ---- クッキー回収 ----
    // 保存先ホストは「この文書自身」のホスト。トップに寄せると
    // iframe 内で set されたクッキーがトップのホストに誤帰属する。
    var _hostForCookies = '';
    try { _hostForCookies = new URL(_BASE).hostname; } catch(e) {}

    // ★ プロキシオリジンは全サイトのcookieが同居する。トップ文書で
    //   ホストが変わったらブラウザ側を掃除して混線を防ぐ。
    if (_IS_TOP_DOC) {
        try {
            var _lastHost = null;
            try { _lastHost = sessionStorage.getItem('__relayHost'); } catch(e) {}
            if (_lastHost !== _hostForCookies) {
                var _parts = String(document.cookie || '').split(';');
                for (var _i = 0; _i < _parts.length; _i++) {
                    var _nm = _parts[_i].split('=')[0].trim();
                    if (!_nm || _nm.indexOf('relay_') === 0 || /^rk\d+_/.test(_nm)) continue;
                    document.cookie = _nm + '=; Max-Age=0; Path=/';
                }
                try { sessionStorage.setItem('__relayHost', _hostForCookies); } catch(e) {}
            }
        } catch(e) {}
    }

    // ★ チャレンジページでは前回の死んだ cf_clearance を先に消す。
    if (_IS_CHALLENGE) {
        try { document.cookie = 'cf_clearance=; Max-Age=0; Path=/'; } catch(e) {}
        try { document.cookie = '__cf_bm=; Max-Age=0; Path=/'; } catch(e) {}
        try {
            if (navigator.sendBeacon) {
                navigator.sendBeacon('/__relay/clear?host=' +
                    encodeURIComponent(_hostForCookies));
            }
        } catch(e) {}
    }

    var _pendingHarvest = {};
    var _flushTimer = null;

    function _recordCookie(raw) {
        if (!_hostForCookies) return;
        var first = String(raw).split(';')[0];
        var idx = first.indexOf('=');
        if (idx <= 0) return;
        var name = first.slice(0, idx).trim();
        var value = first.slice(idx + 1).trim();
        if (!name || !value) return;
        _pendingHarvest[name] = value;
        if (name === 'cf_clearance' || name.indexOf('cf_') === 0) {
            _flushHarvest();
            if (name === 'cf_clearance' && _IS_CHALLENGE) {
                setTimeout(function() {
                    try { location.reload(); } catch(e) {}
                }, 1200);
            }
        } else {
            _scheduleFlush();
        }
    }

    function _scheduleFlush() {
        if (_flushTimer) return;
        _flushTimer = setTimeout(function() { _flushTimer = null; _flushHarvest(); }, 150);
    }

        // Cookie isolation (prototype): page JS sees only this document's host
    // cookies, unprefixed; the real browser jar stores them namespaced.
    function _cookiePrefix() {
        var h = '';
        try { h = new URL(_BASE).hostname || ''; } catch(e) {}
        if (!h) return '';
        var token = btoa(h).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
        return 'rk' + token.length + '_' + token + '_';
    }

try {
        var _cookieDesc = Object.getOwnPropertyDescriptor(Document.prototype, 'cookie');
        if (_cookieDesc && _cookieDesc.set && _cookieDesc.get) {
            Object.defineProperty(document, 'cookie', {
                configurable: true,
                get: function() {
                    var raw = _cookieDesc.get.call(document);
                    var pfx = _cookiePrefix();
                    if (!pfx) return raw;
                    var out = [];
                    var parts = String(raw || '').split(';');
                    for (var _ci = 0; _ci < parts.length; _ci++) {
                        var _t = parts[_ci].trim();
                        if (!_t) continue;
                        var _eq = _t.indexOf('=');
                        var _nm = _eq >= 0 ? _t.slice(0, _eq) : _t;
                        if (_nm.indexOf(pfx) === 0) {
                            out.push(_nm.slice(pfx.length) + (_eq >= 0 ? _t.slice(_eq) : ''));
                        }
                    }
                    return out.join('; ');
                },
                set: function(v) {
                    var s = String(v);
                    var pfx = _cookiePrefix();
                    if (pfx) {
                        var _m = /^(\s*)([^=;]+)/.exec(s);
                        if (_m && _m[2].trim().indexOf(pfx) !== 0 &&
                            _m[2].trim().indexOf('relay_') !== 0) {
                            s = _m[1] + pfx + _m[2].trim() + s.slice(_m[0].length);
                        }
                    }
                    _cookieDesc.set.call(document, s);
                    _recordCookie(v);
                }
            });
        }
    } catch(e) {}

    // ★ reload を跨いで送り切る。keepalive + sendBeacon の二段。
    function _flushHarvest() {
        var names = Object.keys(_pendingHarvest);
        if (!names.length) return;
        var batch = {};
        names.forEach(function(n) { batch[n] = _pendingHarvest[n]; delete _pendingHarvest[n]; });
        var payload = JSON.stringify({
            host: _hostForCookies,
            ua: navigator.userAgent,
            cookies: batch
        });
        try {
            fetch('/__relay/harvest', {
                method: 'POST',
                headers: {'Content-Type': 'application/json'},
                body: payload,
                keepalive: true
            }).catch(function() {});
        } catch(e) {}
        try {
            if (navigator.sendBeacon) {
                navigator.sendBeacon('/__relay/harvest',
                    new Blob([payload], {type: 'application/json'}));
            }
        } catch(e) {}
    }
    setInterval(_flushHarvest, 1000);
    window.addEventListener('load', _flushHarvest);
    window.addEventListener('pagehide', _flushHarvest);
    window.addEventListener('beforeunload', _flushHarvest);

    // 全量を送るのでサーバ側は「置換」として扱い、消えたクッキーを落とせる。
    var _lastCookieSeen = null;
    function _pollCookies() {
        try {
            var c = document.cookie || '';
            if (c === _lastCookieSeen) return;
            _lastCookieSeen = c;
            fetch('/__relay/harvest', {
                method: 'POST',
                headers: {'Content-Type': 'application/json'},
                body: JSON.stringify({
                    host: _hostForCookies,
                    ua: navigator.userAgent,
                    raw: c
                }),
                keepalive: true
            }).catch(function() {});
        } catch(e) {}
    }
    setInterval(_pollCookies, 400);
    _pollCookies();

    // ---- HTML文字列に流し込まれるURLもプロキシへ ----
    function _rewriteHtmlString(html) {
        return String(html).replace(
            /(\s(?:src|href|data|poster|action)\s*=\s*)(["'])([^"']+)\2/gi,
            function(m, p, q, u) { return p + q + _toProxy(u) + q; }
        );
    }
    try {
        var _w = document.write, _wl = document.writeln;
        document.write = function(s) { return _w.call(document, _rewriteHtmlString(s)); };
        document.writeln = function(s) { return _wl.call(document, _rewriteHtmlString(s)); };
    } catch(e) {}
    try {
        var _iah = Element.prototype.insertAdjacentHTML;
        Element.prototype.insertAdjacentHTML = function(p, h) {
            return _iah.call(this, p, _rewriteHtmlString(h));
        };
    } catch(e) {}

    try {
        var _open = window.open;
        window.open = function(url, n, f) { return _open.call(window, _toProxy(url), n, f); };
    } catch(e) {}
    // HTML断片(fetch/XHRで取ってinnerHTMLに入れる部品)の中の相対URLは、
    // 断片自身の場所ではなくホスト文書の<base>基準で解決されるのが
    // ブラウザの仕様。サーバ側でその基準が分かるようヘッダで渡す。
    // (x-relay* は上流へ転送されない)
    function _relayHeaders(init) {
        try {
            var h = new Headers((init && init.headers) || undefined);
            if (!h.has('X-Relay-Doc-Base')) h.set('X-Relay-Doc-Base', _DOC_BASE);
            var out = {};
            if (init) { for (var k in init) out[k] = init[k]; }
            out.headers = h;
            return out;
        } catch(e) { return init; }
    }
    try {
        var _xhrOpen = XMLHttpRequest.prototype.open;
        var _xhrSetHeader = XMLHttpRequest.prototype.setRequestHeader;
        XMLHttpRequest.prototype.open = function(method, url, async, user, password) {
            var pu = _toProxy(url);
            var r;
            if (arguments.length < 3) r = _xhrOpen.call(this, method, pu);
            else if (arguments.length < 4) r = _xhrOpen.call(this, method, pu, async);
            else if (arguments.length < 5) r = _xhrOpen.call(this, method, pu, async, user);
            else r = _xhrOpen.call(this, method, pu, async, user, password);
            try {
                if (typeof pu === 'string' && pu.indexOf('/go?url=') === 0) {
                    _xhrSetHeader.call(this, 'X-Relay-Doc-Base', _DOC_BASE);
                }
            } catch(e) {}
            return r;
        };
    } catch(e) {}
    try {
        var _fetch = window.fetch;
        if (_fetch) {
            window.fetch = function(input, init) {
                if (typeof input === 'string') {
                    var pu1 = _toProxy(input);
                    if (typeof pu1 === 'string' && pu1.indexOf('/go?url=') === 0) {
                        return _fetch.call(this, pu1, _relayHeaders(init));
                    }
                    return _fetch.call(this, pu1, init);
                }
                if (input && input.href && !input.url) return _fetch.call(this, _toProxy(input.href), init);
                if (input && input.url) {
                    var pu = _toProxy(input.url);
                    if (pu === input.url) return _fetch.call(this, input, init);
                    var req = new Request(pu, input);
                    try {
                        var hh = new Headers(req.headers);
                        if (!hh.has('X-Relay-Doc-Base')) hh.set('X-Relay-Doc-Base', _DOC_BASE);
                        req = new Request(req, { headers: hh });
                    } catch(e) {}
                    return _fetch.call(this, req, init);
                }
                return _fetch.call(this, input, init);
            };
        }
    } catch(e) {}

    // ★ Worker。blob の中は素なので fetch / importScripts にシムを注入する。
    try {
        var _OrigWorker = window.Worker;
        if (_OrigWorker) {
            var _shimSrc = '(' + function () {
                var B = '__RELAY_BASE__';
                var PO = '__RELAY_ORIGIN__';
                function p(u) {
                    try {
                        if (/^(data:|blob:|about:|javascript:)/.test(u)) return u;
                        if (u.indexOf('/go?url=') !== -1) return u;
                        var abs = new URL(u, B);
                        // location.href基準で作られたリレーオリジンの絶対URLは
                        // パスが上流のパス。自己参照 /go?url=<リレーURL> に
                        // しないよう上流オリジンへ付け替える。
                        if (PO && abs.origin === PO &&
                            abs.pathname !== '/go' && abs.pathname !== '/ws' &&
                            abs.pathname.indexOf('/__relay/') !== 0) {
                            abs = new URL(abs.pathname + abs.search + abs.hash, B);
                        }
                        return '/go?url=' + encodeURIComponent(abs.href);
                    } catch (e) { return u; }
                }
                try {
                    var f = self.fetch;
                    self.fetch = function (i, o) {
                        if (typeof i === 'string') i = p(i);
                        else if (i && i.url) {
                            var q = p(i.url);
                            if (q !== i.url) i = new Request(q, i);
                        }
                        return f.call(self, i, o);
                    };
                } catch (e) {}
                try {
                    var s = self.importScripts;
                    self.importScripts = function () {
                        var a = [];
                        for (var i = 0; i < arguments.length; i++) a.push(p(String(arguments[i])));
                        return s.apply(self, a);
                    };
                } catch (e) {}
            }.toString() + ')();';
            _shimSrc = _shimSrc.replace('__RELAY_BASE__', JSON.stringify(_DOC_BASE));
            _shimSrc = _shimSrc.replace('__RELAY_ORIGIN__', JSON.stringify(_PROXY_ORIGIN));
            var _WW = function (u, o) {
                var url = String(u);
                var out = url;
                try {
                    if (!(o && o.type === 'module')) {
                        out = URL.createObjectURL(new Blob(
                            ['importScripts(' + JSON.stringify(url) + ');' + _shimSrc],
                            { type: 'text/javascript' }
                        ));
                    }
                } catch (e) { out = url; }
                _trace('worker', url + ' -> ' + out.slice(0, 60));
                return arguments.length > 1 ? new _OrigWorker(out, o) : new _OrigWorker(out);
            };
            _WW.prototype = _OrigWorker.prototype;
            window.Worker = _WW;
        }
    } catch(e) {}

    try {
        if (navigator.sendBeacon) {
            var _sendBeacon = navigator.sendBeacon;
            navigator.sendBeacon = function(url, data) { return _sendBeacon.call(this, _toProxy(url), data); };
        }
    } catch(e) {}
    try {
        if (_DISABLE_SW && navigator.serviceWorker) {
            var _sw = navigator.serviceWorker;
            try {
                if (_sw.getRegistrations) {
                    _sw.getRegistrations().then(function(rs) {
                        rs.forEach(function(r) { try { r.unregister(); } catch(e) {} });
                    }).catch(function() {});
                }
            } catch(e) {}
            var _fakeReg = function() {
                return {
                    scope: _PROXY_ORIGIN + '/',
                    installing: null, waiting: null, active: null,
                    onupdatefound: null,
                    unregister: function() { return Promise.resolve(true); },
                    update: function() { return Promise.resolve(); },
                    addEventListener: function() {},
                    removeEventListener: function() {}
                };
            };
            _sw.register = function() { return Promise.resolve(_fakeReg()); };
            _sw.getRegistration = function() { return Promise.resolve(_fakeReg()); };
            try { _sw.ready = Promise.resolve(_fakeReg()); } catch(e) {}
        } else if (navigator.serviceWorker && navigator.serviceWorker.register) {
            var _registerWorker = navigator.serviceWorker.register.bind(navigator.serviceWorker);
            navigator.serviceWorker.register = function(scriptURL, options) {
                return _registerWorker(_toProxy(scriptURL), options);
            };
        }
    } catch(e) {}

    // ★ withOrigGetter=true なら getter も上流URLに寄せる。
    //   CF が currentScript.src からベースパスを組むため。
    function _patchUrlProperty(proto, property, withOrigGetter) {
        try {
            var descriptor = Object.getOwnPropertyDescriptor(proto, property);
            if (!descriptor || !descriptor.set || !descriptor.get) return;
            Object.defineProperty(proto, property, {
                configurable: true,
                enumerable: descriptor.enumerable,
                get: withOrigGetter
                    ? function() { return _origUrlOf(descriptor.get.call(this)); }
                    : descriptor.get,
                set: function(value) { descriptor.set.call(this, _toProxy(value)); }
            });
        } catch(e) {}
    }
    function _toProxySrcset(value) {
        var raw = String(value || '');
        var candidates = [];
        var current = '';
        var quote = '';
        var parenDepth = 0;
        for (var i = 0; i < raw.length; i++) {
            var ch = raw.charAt(i);
            if (quote) {
                current += ch;
                if (ch === quote) quote = '';
                continue;
            }
            if (ch === '"' || ch === "'") {
                quote = ch; current += ch;
            } else if (ch === '(') {
                parenDepth++; current += ch;
            } else if (ch === ')') {
                parenDepth = Math.max(0, parenDepth - 1); current += ch;
            } else if (ch === ',' && parenDepth === 0) {
                var rest = raw.slice(i + 1);
                var before = current.replace(/\s+$/, '');
                var lastToken = before.split(/\s+/).pop() || '';
                var hasDescriptor = /^\d+(?:\.\d+)?(?:w|x|h)$/i.test(lastToken);
                if (/^\s/.test(rest) || (hasDescriptor && /^\s*\S/.test(rest))) {
                    candidates.push(current); current = '';
                } else {
                    current += ch;
                }
            } else {
                current += ch;
            }
        }
        candidates.push(current);
        return candidates.map(function(candidate) {
            var match = candidate.match(/^(\s*)(\S+)([\s\S]*)$/);
            if (!match) return candidate;
            return match[1] + _toProxy(match[2]) + match[3];
        }).join(', ');
    }
    function _patchSrcsetProperty(proto) {
        try {
            var descriptor = Object.getOwnPropertyDescriptor(proto, 'srcset');
            if (!descriptor || !descriptor.set || !descriptor.get) return;
            Object.defineProperty(proto, 'srcset', {
                configurable: true, get: descriptor.get,
                set: function(value) { descriptor.set.call(this, _toProxySrcset(value)); }
            });
        } catch(e) {}
    }
    try {
        var _nativeSetAttribute = Element.prototype.setAttribute;
        Element.prototype.setAttribute = function(name, value) {
            var attr = String(name).toLowerCase();
            var tag = String(this.tagName || '').toLowerCase();
            if (attr === 'src') {
                value = _toProxy(value);
            } else if (attr === 'srcset' && (tag === 'img' || tag === 'source')) {
                value = _toProxySrcset(value);
            } else if (attr === 'href' || attr === 'poster' || attr === 'data') {
                value = _toProxy(value);
            }
            return _nativeSetAttribute.call(this, name, value);
        };
    } catch(e) {}
    _patchUrlProperty(window.HTMLScriptElement && HTMLScriptElement.prototype, 'src', true);
    _patchUrlProperty(window.HTMLLinkElement && HTMLLinkElement.prototype, 'href', true);
    _patchUrlProperty(window.HTMLImageElement && HTMLImageElement.prototype, 'src');
    _patchSrcsetProperty(window.HTMLImageElement && HTMLImageElement.prototype);
    _patchSrcsetProperty(window.HTMLSourceElement && HTMLSourceElement.prototype);
    _patchUrlProperty(window.HTMLMediaElement && HTMLMediaElement.prototype, 'src');
    _patchUrlProperty(window.HTMLSourceElement && HTMLSourceElement.prototype, 'src');
    _patchUrlProperty(window.HTMLTrackElement && HTMLTrackElement.prototype, 'src');
    _patchUrlProperty(window.HTMLIFrameElement && HTMLIFrameElement.prototype, 'src');
    _patchUrlProperty(window.HTMLObjectElement && HTMLObjectElement.prototype, 'data');
    _patchUrlProperty(window.HTMLEmbedElement && HTMLEmbedElement.prototype, 'src');
    _patchUrlProperty(window.HTMLAnchorElement && HTMLAnchorElement.prototype, 'href');
    _patchUrlProperty(window.HTMLAreaElement && HTMLAreaElement.prototype, 'href');
    try {
        var _formActionDesc = Object.getOwnPropertyDescriptor(HTMLFormElement.prototype, 'action');
        if (_formActionDesc && _formActionDesc.get && _formActionDesc.set) {
            Object.defineProperty(HTMLFormElement.prototype, 'action', {
                configurable: true,
                get: _formActionDesc.get,
                set: function(v) { _formActionDesc.set.call(this, _toProxy(v)); }
            });
        }
    } catch(e) {}
    try {
        var _FontFace = window.FontFace;
        if (_FontFace) {
            window.FontFace = function(family, source, descriptors) {
                if (typeof source === 'string') {
                    source = source.replace(/url\(\s*(['"]?)([^'")]+)\1\s*\)/gi,
                        function(match, quote, url) {
                            return 'url(' + quote + _toProxy(url) + quote + ')';
                        });
                }
                return new _FontFace(family, source, descriptors);
            };
            window.FontFace.prototype = _FontFace.prototype;
        }
    } catch(e) {}

    // ---- デバッグ可視化 ----
    if (_TRACE_DEBUG) {
        try {
            var _ce = document.createElement;
            document.createElement = function(tag) {
                var el = _ce.call(document, tag);
                var t = String(tag).toLowerCase();
                if (t === 'iframe' || t === 'script' || t === 'link') _trace('create', t);
                return el;
            };
        } catch(e) {}
        try {
            var _ac = Node.prototype.appendChild;
            Node.prototype.appendChild = function(n) {
                var r = _ac.call(this, n);
                try {
                    var t = String((n && n.tagName) || '').toLowerCase();
                    if (t === 'iframe') {
                        _trace('append:iframe', n.getAttribute('src') ||
                            (n.hasAttribute('srcdoc') ? 'srcdoc' : 'none'));
                    }
                } catch(e) {}
                return r;
            };
        } catch(e) {}
    // ---- postMessage / MessageEvent 互換（Turnstile / Cloudflare チャレンジ） ----
    try {
        var _protoPm = Window.prototype.postMessage;
        var _pmWrapper = function(m, o, tr) {
            var effOrigin = o;
            if (typeof o === 'string' && o !== '/' && o !== '*') {
                effOrigin = '*';
            }
            try {
                if (_TRACE_DEBUG) {
                    _trace('postMessage',
                        String(o).slice(0, 40) + ' -> ' + String(effOrigin) + ' | ' +
                        String((m && (m.type || m.cmd)) || m).slice(0, 80));
                }
            } catch(e) {}
            if (arguments.length > 2) {
                return _protoPm.call(this, m, effOrigin, tr);
            }
            return _protoPm.call(this, m, effOrigin);
        };
        Window.prototype.postMessage = _pmWrapper;
        window.postMessage = _pmWrapper;
    } catch(e) {}
    try {
        var _origMsgOriginDesc = Object.getOwnPropertyDescriptor(MessageEvent.prototype, 'origin');
        if (_origMsgOriginDesc && _origMsgOriginDesc.get) {
            var _selfOrigin = '';
            try { _selfOrigin = new URL(_BASE).origin; } catch(e) {}
            var _selfHost = '';
            try { _selfHost = new URL(_BASE).hostname; } catch(e) {}
            Object.defineProperty(MessageEvent.prototype, 'origin', {
                configurable: true,
                enumerable: true,
                get: function() {
                    var rawOrigin = _origMsgOriginDesc.get.call(this);
                    if (rawOrigin === _PROXY_ORIGIN) {
                        // 送信元はプロキシオリジンしかありえないので、
                        // 原則はこの文書自身のオリジンに読み替える。
                        // Turnstile の iframe だけはトップのオリジンを返す。
                        if (_selfHost === 'challenges.cloudflare.com') {
                            return _hostForCookies
                                ? ('https://' + _hostForCookies)
                                : _selfOrigin;
                        }
                        return _selfOrigin || rawOrigin;
                    }
                    return rawOrigin;
                }
            });
        }
    } catch(e) {}
        try {
            var _csd = Object.getOwnPropertyDescriptor(Document.prototype, 'currentScript');
            if (_csd && _csd.get) {
                Object.defineProperty(document, 'currentScript', {
                    configurable: true,
                    get: function() {
                        var s = _csd.get.call(document);
                        try { _trace('currentScript', String((s && s.src) || '-')); } catch(e) {}
                        return s;
                    }
                });
            }
        } catch(e) {}
        setInterval(function() {
            try {
                var fr = document.getElementsByTagName('iframe');
                var info = 'frames=' + fr.length;
                for (var i = 0; i < fr.length && i < 3; i++) {
                    var s = fr[i].getAttribute('src');
                    if (!s && fr[i].hasAttribute('srcdoc')) s = 'srcdoc';
                    info += ' | ' + String(s || '-').slice(0, 90);
                }
                info += ' | rs=' + document.readyState;
                info += ' | ck=' + (document.cookie ? 'y' : 'n');
                info += ' | top=' + (_isTopFrame ? 1 : 0);
                info += ' | url=' + String(location.href).slice(-70);
                _trace('hb', info);
            } catch(e) {}
        }, _HEARTBEAT_MS);
    }

    if (typeof window.jQuery !== 'undefined') {
        window.__realjQuery = window.jQuery;
        window.__real$ = window.$;
    }
    window.addEventListener('DOMContentLoaded', function() {
        if (typeof window.jQuery === 'undefined' && window.__realjQuery) {
            window.jQuery = window.__realjQuery;
            window.$ = window.__real$;
        }
    }, {once: true});
    try {
        var _finishUnitySplash = function() {
            if (!window.unityGame) return;
            if (typeof window.SetPostloadProgress !== 'function' ||
                typeof window.HideSplashScreen !== 'function') return;
            try {
                window.SetPostloadProgress(1);
                window.HideSplashScreen();
                clearInterval(_unitySplashTimer);
            } catch(e) {}
        };
        var _unitySplashTimer = setInterval(_finishUnitySplash, 250);
        setTimeout(function() { clearInterval(_unitySplashTimer); }, 300000);
    } catch(e) {}
})();
"""


def build_protect_script(base_url, is_challenge=False, is_top_doc=False, doc_base=None):
    # 保護スクリプト本体は /__relay/protect.js として外出しし、ブラウザに
    # キャッシュさせる。ここでは実行時設定（__RELAY_CFG）の注入コードだけ返す。
    cfg = {
        "base": base_url,
        "docBase": doc_base or base_url,
        "disableSw": DISABLE_SW,
        "isChallenge": is_challenge,
        "isTopDoc": is_top_doc,
        "popupGuard": POPUP_GUARD,
        "popupSameFrame": POPUP_GUARD_SAME_FRAME,
        "popupBlockVoid": POPUP_GUARD_BLOCK_VOID,
        "popupBlockExternal": POPUP_GUARD_BLOCK_EXTERNAL,
        "popupAllow": sorted(POPUP_GUARD_ALLOW_HOSTS),
        "uniDirect": bool(globals().get("UNI_DIRECT_DETAIL", True)),
    }
    return (
        "window.__RELAY_CFG = "
        + json.dumps(cfg, ensure_ascii=False).replace("</", "<\\/")
        + ";"
    )


def protect_markup(base_url, is_challenge=False, is_top_doc=False, nonce=None):
    attrs = f' nonce="{nonce}"' if nonce else ""
    return (
        f"<script{attrs}>//<![CDATA[\n"
        + build_protect_script(base_url, is_challenge, is_top_doc)
        + f"\n//]]></script>"
        + f'<script src="/__relay/protect.js?v=55"{attrs}></script>'
    )


def attach_protect_script(
    soup, base_url, is_challenge=False, is_top_doc=False, nonce=None
):
    node = soup.new_tag("script")
    if nonce:
        node["nonce"] = nonce
    _doc_base = base_url
    try:
        _bt = soup.find("base", href=True)
        if _bt is not None:
            _bh = abs_url(base_url, _bt.get("href"))
            if _bh and str(_bh).startswith(("http://", "https://")):
                _doc_base = str(_bh)
    except Exception:
        pass
    node.string = (
        "//<![CDATA[\n"
        + build_protect_script(
            base_url, is_challenge=is_challenge, is_top_doc=is_top_doc,
            doc_base=_doc_base,
        )
        + "\n//]]>"
    )
    if soup.head:
        soup.head.insert(0, node)
    elif soup.body:
        soup.body.insert(0, node)
    else:
        soup.insert(0, node)
    ext = soup.new_tag("script")
    ext["src"] = "/__relay/protect.js?v=55"
    if nonce:
        ext["nonce"] = nonce
    node.insert_after(ext)
    return node


def inject_markup_raw(body, markup):
    html = body.decode("utf-8", errors="replace")
    for pattern in (r"<head[^>]*>", r"<html[^>]*>"):
        m = re.search(pattern, html, re.IGNORECASE)
        if m:
            return (html[: m.end()] + markup + html[m.end() :]).encode("utf-8")
    m = re.match(r"\s*<!doctype[^>]*>", html, re.IGNORECASE)
    if m:
        return (html[: m.end()] + markup + html[m.end() :]).encode("utf-8")
    return (markup + html).encode("utf-8")


# ============ セッション ============
_FP_IMPERSONATE_FAILED = set()
_FP_IMPERSONATE_LOCK = threading.Lock()


def pick_impersonate(target):
    with _FP_IMPERSONATE_LOCK:
        if target and target not in _FP_IMPERSONATE_FAILED:
            return target
    for major in sorted(_CHROME_TARGETS, reverse=True):
        t = _CHROME_TARGETS[major]
        with _FP_IMPERSONATE_LOCK:
            if t not in _FP_IMPERSONATE_FAILED:
                return t
    return None


sessions = {}
_sessions_lock = threading.Lock()
SESSIONS_MAX = 512
SESSION_TTL = 3600


class UserSessions:
    __slots__ = ("http", "fp", "used", "lock", "auth_origins")

    def __init__(self):
        self.lock = threading.Lock()
        self.used = time.time()

        self.http = requests.Session()
        adapter = requests.adapters.HTTPAdapter(
            pool_connections=10, pool_maxsize=32, max_retries=1
        )
        self.http.mount("http://", adapter)
        self.http.mount("https://", adapter)

        self.fp = crequests.Session(
            impersonate=CF_IMPERSONATE,
            default_headers=True,
            timeout=25,
        )
        self.fp.headers.update({"Accept-Language": "ja-JP,ja;q=0.9,en-US;q=0.8"})

        self.auth_origins = set()


def current_uid():
    uid = session.get("uid")
    if not uid:
        uid = str(uuid.uuid4())
        session["uid"] = uid
    return uid


def _gc_sessions():
    now = time.time()
    with _sessions_lock:
        if len(sessions) <= SESSIONS_MAX:
            stale = [u for u, s in sessions.items() if now - s.used > SESSION_TTL]
        else:
            ordered = sorted(sessions.items(), key=lambda kv: kv[1].used)
            stale = [u for u, _ in ordered[: max(1, len(ordered) - SESSIONS_MAX)]]
        for uid in stale:
            us = sessions.pop(uid, None)
            if us:
                for sess in (us.http, us.fp):
                    try:
                        sess.close()
                    except Exception:
                        pass


def get_user_sessions():
    uid = current_uid()
    with _sessions_lock:
        us = sessions.get(uid)
        if us is None:
            us = UserSessions()
            sessions[uid] = us
        us.used = time.time()
    return us


def _mirror_to_http(us):
    try:
        for name, value in list(us.fp.cookies.items()):
            try:
                us.http.cookies.set(name, value)
            except Exception:
                pass
    except Exception:
        pass


# ============ 接続リトライ / サーキットブレーカー ============
_host_fail_state = {}
_host_fail_lock = threading.Lock()


def _host_key(url):
    try:
        return (urlparse(url).hostname or "").lower()
    except Exception:
        return ""


def _host_fail_count(host):
    if not host:
        return 0
    with _host_fail_lock:
        st = _host_fail_state.get(host)
        if not st:
            return 0
        if time.time() - st[1] > HOST_FAIL_WINDOW:
            _host_fail_state.pop(host, None)
            return 0
        return st[0]


def _host_fail(host):
    if not host:
        return
    now = time.time()
    with _host_fail_lock:
        st = _host_fail_state.get(host)
        if not st or now - st[1] > HOST_FAIL_WINDOW:
            _host_fail_state[host] = (1, now)
        else:
            _host_fail_state[host] = (st[0] + 1, now)
        if len(_host_fail_state) > 2048:
            cutoff = now - HOST_FAIL_WINDOW
            for k in [k for k, v in _host_fail_state.items() if v[1] < cutoff]:
                _host_fail_state.pop(k, None)


def _host_ok(host):
    if not host:
        return
    with _host_fail_lock:
        _host_fail_state.pop(host, None)


def _is_image_target(url, headers):
    if url_extension(url) in _IMAGE_EXT:
        return True
    dest = (headers.get("Sec-Fetch-Dest") or "").strip().lower()
    if dest == "image":
        return True
    accept = (headers.get("Accept") or "").lstrip().lower()
    return accept.startswith("image/")


def _timeout_for(host, timeout, image=False):
    """connect を短く切り、read は呼び出し側の意図を保つ。画像は read を延長。"""
    connect, read = timeout if isinstance(timeout, tuple) else (timeout, timeout)
    connect = min(float(connect), CONNECT_TIMEOUT)
    if _host_fail_count(host) >= 2:
        connect = min(connect, DEGRADED_CONNECT_TIMEOUT)
    if image:
        read = max(float(read), IMAGE_READ_TIMEOUT)
    return (connect, read)


def _is_conn_error(exc):
    name = type(exc).__name__.lower()
    if "timeout" in name or "connection" in name:
        return True
    text = str(exc).lower()
    return any(
        t in text
        for t in (
            "timed out",
            "curl: (7)",
            "curl: (28)",
            "curl: (35)",
            "curl: (52)",
            "curl: (56)",
            "connection reset",
            "connection refused",
            "failed to connect",
        )
    )


def _swap_host(url, new_host):
    p = urlparse(url)
    netloc = f"{new_host}:{p.port}" if p.port else new_host
    return urlunparse(p._replace(netloc=netloc))


def _perform(
    us, method, url, headers, data, timeout, stream, impersonate, direct=False
):
    resp = us.fp.request(
        method,
        url,
        headers=finalize_headers(headers),  # ← 追加
        data=data,
        stream=stream,
        timeout=timeout,
        verify=UPSTREAM_VERIFY,
        allow_redirects=True,
        impersonate=impersonate,
        accept_encoding=ACCEPT_ENCODING,
        proxies=None if direct else upstream_proxy_map(),
    )
    _mirror_to_http(us)
    return resp


# プロキシ経由でも直接でも届かない画像ホストは、しばらく
# プレースホルダ（1x1 GIF）で即返ししてエラーの洪水を止める。
IMAGE_DEAD_PLACEHOLDER = os.environ.get("IMAGE_DEAD_PLACEHOLDER", "1").strip() != "0"
_IMG_DEAD_TTL = 600.0
_IMG_PLACEHOLDER = base64.b64decode(
    "R0lGODlhAQABAIAAAAAAAP///yH5BAEAAAAALAAAAAABAAEAAAIBRAA7"
)
_img_dead_hosts = {}
_img_dead_lock = threading.Lock()


def _img_placeholder_resp():
    r = requests.Response()
    r.status_code = 200
    r._content = _IMG_PLACEHOLDER
    r.raw = io.BytesIO(_IMG_PLACEHOLDER)
    r.headers["Content-Type"] = "image/gif"
    r.headers["Content-Length"] = str(len(_IMG_PLACEHOLDER))
    return r


def _perform_fresh(method, url, headers, timeout, stream, impersonate, direct):
    """セッション/クッキー無しの素の取得 (520対策の最終段)。

    Cookie・sec-ch-ua系を落とし、UAを impersonate と揃え、
    Accept-Encoding も gzip/deflate だけにして、ヘッダ不整合の
    要因をまとめて外す。
    """
    h = {
        k: v
        for k, v in (headers or {}).items()
        if k.lower() not in ("cookie", "sec-ch-ua", "sec-ch-ua-mobile",
                             "sec-ch-ua-platform", "accept-encoding")
    }
    h["User-Agent"] = REAL_CHROME_UA
    return crequests.request(
        method,
        url,
        headers=finalize_headers(h),
        stream=stream,
        timeout=timeout,
        verify=UPSTREAM_VERIFY,
        allow_redirects=True,
        impersonate=impersonate or CF_IMPERSONATE,
        accept_encoding="gzip, deflate",
        proxies={} if direct else upstream_proxy_map(),
    )


def do_request(us, method, url, headers, data, timeout, stream, impersonate):
    image = _is_image_target(url, headers)
    host = _host_key(url)
    if image and method == "GET" and IMAGE_DEAD_PLACEHOLDER:
        with _img_dead_lock:
            dead_ts = _img_dead_hosts.get(host)
        if dead_ts and (time.time() - dead_ts) < _IMG_DEAD_TTL:
            return _img_placeholder_resp()
    degraded = _host_fail_count(host) >= HOST_FAIL_THRESHOLD
    if degraded:
        budget = 2 if image else 1
    else:
        budget = 1 + (RETRY_ATTEMPTS_IMAGE if image else RETRY_ATTEMPTS)
    if not image and method in ("GET", "HEAD"):
        budget = max(budget, 4)  # 520対策ラダー (main-54)
    attempt = 0
    used_fallback = False
    used_direct = False
    fresh_stage = 0

    while True:
        attempt += 1
        try:
            if fresh_stage:
                resp = _perform_fresh(
                    method,
                    url,
                    headers,
                    _timeout_for(host, timeout, image),
                    stream,
                    impersonate,
                    direct=used_direct,
                )
            else:
                resp = _perform(
                    us,
                    method,
                    url,
                    headers,
                    data,
                    _timeout_for(host, timeout, image),
                    stream,
                    impersonate,
                    direct=used_direct,
                )
            if (
                not image
                and method in ("GET", "HEAD")
                and resp.status_code in (502, 503, 504, 520, 521, 522, 523, 524)
                and attempt < budget
            ):
                # 上流CFの520等への対策ラダー (main-54):
                #  1回目: プロキシ⇔直接を切替
                #  2回目: クッキー/ヘッダ不整合を外した素の取得
                #  3回目: 素の取得 + 経路切替 + 別impersonate
                try:
                    resp.close()
                except Exception:
                    pass
                _host_fail(host)
                if attempt == 1:
                    if upstream_proxy_map():
                        used_direct = not used_direct
                elif attempt == 2:
                    fresh_stage = 1
                    invalidate_cf(host)
                else:
                    fresh_stage = 2
                    if upstream_proxy_map():
                        used_direct = not used_direct
                    impersonate = pick_impersonate(None)
                delay = RETRY_BACKOFF * attempt + random.uniform(0, 0.3)
                log.info(
                    "upstream %d retry %d/%d %s direct=%s in %.1fs",
                    resp.status_code,
                    attempt,
                    budget - 1,
                    host,
                    used_direct,
                    delay,
                )
                time.sleep(delay)
                continue
            if image and resp.status_code in IMAGE_RETRY_STATUS and attempt < budget:
                try:
                    resp.close()
                except Exception:
                    pass
                _host_fail(host)
                delay = RETRY_BACKOFF * attempt + random.uniform(0, 0.3)
                log.info(
                    "image retry %d/%d %s status=%d in %.1fs",
                    attempt,
                    budget - 1,
                    host,
                    resp.status_code,
                    delay,
                )
                time.sleep(delay)
                continue
            _host_ok(host)
            return resp
        except Exception as exc:
            name = type(exc).__name__.lower()
            text = str(exc).lower()

            if impersonate and ("impersonate" in name or "impersonate" in text):
                log.warning("impersonate failed (%s), falling back", impersonate)
                with _FP_IMPERSONATE_LOCK:
                    _FP_IMPERSONATE_FAILED.add(impersonate)
                impersonate = pick_impersonate(None)
                continue

            conn_error = _is_conn_error(exc)
            if conn_error:
                _host_fail(host)

            # 上流プロキシ（WARP/SOCKS）側の接続失敗なら、直接接続で
            # 一度だけやり直す。一部CDNはプロキシ越しだと届かない。
            proxy_error = (
                "proxy" in name
                or "socks" in text
                or "curl: (97)" in text
                or "curl: (7)" in text
            )
            if (
                proxy_error
                and not used_direct
                and not used_fallback
                and method in ("GET", "HEAD")
                and upstream_proxy_map()
            ):
                used_direct = True
                log.warning(
                    "proxy bypass: retry direct %s (%s)", host, type(exc).__name__
                )
                continue

            # 同一CDNの別ホストへ一度だけ退避
            if conn_error and not used_fallback and method in ("GET", "HEAD"):
                alt = HOST_FALLBACKS.get(host)
                if alt:
                    used_fallback = True
                    log.warning("host fallback %s -> %s", host, alt)
                    url = _swap_host(url, alt)
                    host = alt
                    attempt = 0
                    budget = 1 + (RETRY_ATTEMPTS_IMAGE if image else RETRY_ATTEMPTS)
                    continue

            if not conn_error or attempt >= budget:
                # プロキシ経由・直接の両方で届かなかった画像ホストは
                # 到達不能として記録し、次回からプレースホルダで返す
                if (
                    image
                    and method == "GET"
                    and IMAGE_DEAD_PLACEHOLDER
                    and (used_direct or not upstream_proxy_map())
                ):
                    with _img_dead_lock:
                        _img_dead_hosts[host] = time.time()
                    log.info("image host unreachable, placeholder on: %s", host)
                raise

            delay = RETRY_BACKOFF * attempt + random.uniform(0, 0.3)
            log.info(
                "retry %d/%d %s in %.1fs (%s)",
                attempt,
                budget - 1,
                host,
                delay,
                type(exc).__name__,
            )
            time.sleep(delay)


def iter_body(resp):
    sent = 0
    try:
        for chunk in resp.iter_content():
            if chunk:
                sent += len(chunk)
                yield chunk
    except Exception as exc:
        log.info("upstream stream aborted after %d bytes: %s", sent, exc)
    finally:
        try:
            resp.close()
        except Exception:
            pass


# ============ ヘルパ ============
def guess_charset_from_bytes(data, headers=None):
    if headers:
        ct = headers.get("Content-Type", "") or ""
        m = re.search(r'charset=["\']?([^"\'\s;>]+)', ct, re.IGNORECASE)
        if m:
            return m.group(1)
    head = data[:4096]
    m = re.search(rb'<meta[^>]+charset=["\']?\s*([^"\'\s;>]+)', head, re.IGNORECASE)
    if m:
        enc = m.group(1).decode("ascii", errors="ignore").strip()
        if enc:
            return enc
    m2 = re.search(rb'charset=([^\s"\'>;]+)', head, re.IGNORECASE)
    if m2:
        enc = m2.group(1).decode("ascii", errors="ignore").strip()
        if enc:
            return enc
    detected = chardet.detect(data)
    enc = detected.get("encoding")
    if enc and detected.get("confidence", 0) >= 0.7:
        return enc
    return "utf-8"


def detect_encoding_from(body, headers):
    return guess_charset_from_bytes(body, headers)


def url_extension(url):
    return os.path.splitext(urlparse(url).path)[1].lower()


def clean_url_for_mime(url):
    return urlunparse(urlparse(url)._replace(query="", fragment=""))


SCHEME_FIX_RE = re.compile(r"^(https?):/{3,}", re.IGNORECASE)
MULTISLASH_RE = re.compile(r"(?<!:)/{2,}")
WS_RE = re.compile(r"\s+")
_STRAY_PCT_RE = re.compile(r"%(?![0-9A-Fa-f]{2})")
_NON_LATIN1_RE = re.compile(r"[^\x20-\x7e]")


def _idna_netloc(parsed):
    """ホストだけ punycode 化した netloc を返す。"""
    netloc = parsed.netloc
    host = parsed.hostname or ""
    if not host or host.isascii():
        return netloc
    try:
        ascii_host = host.encode("idna").decode("ascii")
    except Exception:
        return netloc
    userinfo = netloc.rsplit("@", 1)[0] + "@" if "@" in netloc else ""
    port = f":{parsed.port}" if parsed.port else ""
    return userinfo + ascii_host + port


def encode_url(u):
    """ヘッダ・上流に渡せる純 ASCII の URL にする。"""
    p = urlparse(u)
    return urlunparse(
        (
            p.scheme,
            _idna_netloc(p),
            quote(_STRAY_PCT_RE.sub("%25", p.path), safe="/:@!$&'()*+,;=~"),
            p.params,
            quote(_STRAY_PCT_RE.sub("%25", p.query), safe="=&+%/:@!$'()*,;?~"),
            p.fragment,
        )
    )


def _hdr_safe(value):
    """latin-1 に収まらない文字を UTF-8 の %XX に落とす。改行も潰す。"""
    if value is None:
        return ""
    v = str(value).replace("\r", " ").replace("\n", " ")
    try:
        v.encode("latin-1")
        return v
    except UnicodeEncodeError:
        pass
    out = []
    for ch in v:
        try:
            ch.encode("latin-1")
            out.append(ch)
        except UnicodeEncodeError:
            out.append("".join(f"%{b:02X}" for b in ch.encode("utf-8")))
    return "".join(out)


def finalize_headers(headers):
    """送信直前に全ヘッダ値を ASCII 安全にする。空値は落とす。"""
    out = {}
    for key, value in headers.items():
        if value is None or value == "":
            continue
        out[key] = _hdr_safe(value)
    return out


def normalize_input_url(u: str) -> str:
    if not u:
        return ""
    u = u.strip()
    u = WS_RE.sub(" ", u).strip().strip("'\"")
    if re.match(r"^(?:about|data|blob|file|javascript|mailto|tel):", u, re.IGNORECASE):
        return u
    if u.startswith("//"):
        u = "https:" + u
    if not re.match(r"^[a-zA-Z][a-zA-Z0-9+\-.]*://", u):
        host_part = u.split("/")[0].split("?")[0].split(":")[0]
        scheme = (
            "http" if ("." not in host_part or host_part == "localhost") else "https"
        )
        u = scheme + "://" + u.lstrip("/")
    u = SCHEME_FIX_RE.sub(r"\1://", u)
    pu = urlparse(u)
    fixed = pu.scheme + "://" + _idna_netloc(pu) + MULTISLASH_RE.sub("/", pu.path)
    if pu.params:
        fixed += ";" + pu.params
    if pu.query:
        fixed += "?" + pu.query
    if pu.fragment:
        fixed += "#" + pu.fragment
    return fixed


def original_page_url_from_referer(referer, proxy_host=None, original_origin=None):
    try:
        origin = urlparse(str(original_origin or ""))
        has_origin = origin.scheme in ("http", "https") and bool(origin.netloc)
        fallback = (
            urlunparse((origin.scheme, origin.netloc, "/", "", "", ""))
            if has_origin
            else ""
        )

        if referer:
            parsed = urlparse(str(referer))
            params = dict(parse_qsl(parsed.query, keep_blank_values=True))
            candidate = params.get("url", "")
            if candidate:
                candidate_parsed = urlparse(candidate)
                if (
                    candidate_parsed.scheme in ("http", "https")
                    and candidate_parsed.netloc
                ):
                    return candidate
            if proxy_host and parsed.netloc.lower() == str(proxy_host).lower():
                if has_origin:
                    return urlunparse(
                        (
                            origin.scheme,
                            origin.netloc,
                            parsed.path,
                            parsed.params,
                            parsed.query,
                            parsed.fragment,
                        )
                    )
                return ""
            if (
                parsed.scheme in ("http", "https")
                and parsed.netloc
                and parsed.hostname not in {"127.0.0.1", "localhost"}
            ):
                if has_origin and parsed.netloc.lower() != origin.netloc.lower():
                    return fallback
                return str(referer)
        if has_origin:
            return fallback
    except Exception:
        pass
    return ""


def abs_url(base, val):
    if not val or isinstance(val, bytes) or str(val).startswith("data:"):
        return val
    v = str(val).strip().strip("\"'")
    if v.startswith("//"):
        v = "https:" + v
    if re.match(r"^(javascript:|mailto:|tel:|about:|blob:|file:|#)", v, re.IGNORECASE):
        return v
    return urljoin(base, v)


_INTERNAL_PREFIXES = ("/go?", "/ws?", "/__relay/")


def make_proxy_url(url, base):
    if not url:
        return url
    url_str = str(url).strip()
    if url_str.startswith(_INTERNAL_PREFIXES):
        return url_str
    if re.match(
        r"^(data:|javascript:|mailto:|tel:|about:|blob:|file:|#)",
        url_str,
        re.IGNORECASE,
    ):
        return url_str
    absu = abs_url(base, url_str)
    if not absu or str(absu).startswith("data:"):
        return absu
    try:
        parsed = urlparse(str(absu))
        if (
            parsed.hostname or ""
        ).lower() == "imasdk.googleapis.com" and parsed.path.startswith(
            "/js/sdkloader/"
        ):
            return url_str if url_str.startswith("//") else str(absu)
    except Exception:
        pass
    if "/go?url=" in str(absu):
        return url_str
    return "/go?url=" + quote(str(absu), safe="")


def unwrap_double_proxy(target_url):
    p = urlparse(target_url)
    if p.path.rstrip("/") != "/go":
        return target_url
    params = dict(parse_qsl(p.query, keep_blank_values=True))
    inner = params.get("url", "")
    if not inner:
        return target_url
    ip = urlparse(inner)
    if ip.scheme not in ("http", "https") or not ip.netloc:
        return target_url
    if ip.netloc.lower() != p.netloc.lower():
        return target_url
    return inner


# ============ プライベートアドレス判定（SSRF対策） ============
def host_is_public(host):
    if not host:
        return False
    h = host.strip("[]").lower()
    if h == "localhost" or h.endswith(".local") or h.endswith(".internal"):
        return False
    if re.fullmatch(r"[0-9.]+", h) or ":" in h:
        try:
            return ipaddress.ip_address(h).is_global
        except ValueError:
            return False
    return "." in h


# ============ sec-fetch-* ============
_DEST_BY_EXT = {
    ".jpg": "image",
    ".jpeg": "image",
    ".jpe": "image",
    ".jfif": "image",
    ".png": "image",
    ".apng": "image",
    ".gif": "image",
    ".webp": "image",
    ".avif": "image",
    ".bmp": "image",
    ".svg": "image",
    ".ico": "image",
    ".tif": "image",
    ".tiff": "image",
    ".heic": "image",
    ".css": "style",
    ".js": "script",
    ".mjs": "script",
    ".woff": "font",
    ".woff2": "font",
    ".ttf": "font",
    ".otf": "font",
    ".mp4": "video",
    ".webm": "video",
    ".ts": "video",
    ".mp3": "audio",
    ".m4a": "audio",
    ".vtt": "track",
}

_NO_CORS_DESTS = {"image", "style", "script", "font", "video", "audio", "track"}

# 2ラベル比較だと co.uk / *.github.io などで誤判定するので
# よくある複合TLDだけは3ラベルで見る。
_MULTI_LABEL_SUFFIXES = {
    "co.uk",
    "org.uk",
    "ac.uk",
    "gov.uk",
    "co.jp",
    "ne.jp",
    "or.jp",
    "ac.jp",
    "go.jp",
    "com.au",
    "net.au",
    "co.nz",
    "co.kr",
    "or.kr",
    "com.br",
    "com.cn",
    "com.tw",
    "co.in",
    "com.mx",
    "com.tr",
    "com.sg",
    "co.za",
    "github.io",
    "vercel.app",
    "netlify.app",
    "pages.dev",
    "workers.dev",
    "herokuapp.com",
    "blogspot.com",
}


def _registrable(host):
    parts = (host or "").split(".")
    if len(parts) >= 3 and ".".join(parts[-2:]) in _MULTI_LABEL_SUFFIXES:
        return ".".join(parts[-3:])
    return ".".join(parts[-2:]) if len(parts) >= 2 else host


def _site_relation(target_host, page_host):
    if not page_host:
        return "none"
    if target_host == page_host:
        return "same-origin"
    if _registrable(target_host) == _registrable(page_host):
        return "same-site"
    return "cross-site"


def sec_fetch_headers(incoming, target_url, target_host, page_url):
    dest = (incoming.get("Sec-Fetch-Dest") or "").strip()
    if not dest:
        dest = _DEST_BY_EXT.get(url_extension(target_url), "empty")
    mode = (incoming.get("Sec-Fetch-Mode") or "").strip()
    if not mode:
        if dest == "document":
            mode = "navigate"
        elif dest in _NO_CORS_DESTS:
            mode = "no-cors"
        else:
            mode = "cors"
    page_host = (urlparse(page_url).hostname or "").lower() if page_url else ""
    out = {
        "Sec-Fetch-Dest": dest,
        "Sec-Fetch-Mode": mode,
        "Sec-Fetch-Site": _site_relation(target_host, page_host),
    }
    if dest == "document":
        out["Sec-Fetch-User"] = "?1"
    return out


def detect_next_page_url(soup, base_url):
    for link in soup.find_all("link", rel="next"):
        href = link.get("href")
        if href:
            return (
                href if href.startswith(_INTERNAL_PREFIXES) else abs_url(base_url, href)
            )

    next_keywords = [
        "次へ",
        "次ページ",
        "next",
        "次",
        "続きを読む",
        ">>",
        "→",
        "進む",
        "続き",
        "下へ",
        "next page",
    ]
    for a in soup.find_all("a", href=True):
        text = (a.get_text() or "").lower().strip()
        href = a.get("href")
        if not href or href == "#" or href.startswith("javascript:"):
            continue
        next_url = (
            href if href.startswith(_INTERNAL_PREFIXES) else abs_url(base_url, href)
        )
        if next_url and not str(next_url).startswith("javascript:"):
            for keyword in next_keywords:
                if keyword.lower() in text:
                    return next_url
    return None


# ============ HTML 書き換え ============
def rewrite_html_urls(soup, base_url):
    # Honor the document's <base href>: sites that declare one resolve
    # their relative links against it (usually the site root), NOT
    # against the page URL. Resolving against the page URL instead
    # produced URLs like /vod/detail/id/index.php/vod/play/... (the
    # play path appended under the detail page's directory), which
    # 404 and make the unified player fail with "resolve failed".
    page_url = base_url
    _base_tag = soup.find("base", href=True)
    if _base_tag is not None:
        _bh = abs_url(page_url, _base_tag.get("href"))
        if _bh and str(_bh).startswith(("http://", "https://")):
            base_url = str(_bh)
    IMG_LAZY_ATTRS = [
        "data-src",
        "data-lazy-src",
        "data-original",
        "data-image",
        "data-file",
        "data-thumb",
        "data-url",
        "data-img",
        "data-echo",
        "data-original-src",
        "data-hi-res",
        "data-full",
    ]
    IMG_SRCSET_ATTRS = ["srcset", "data-srcset"]
    IMG_BG_ATTRS = ["data-bg", "data-background", "data-background-image"]

    tags_attrs = {
        "iframe": ["src"],
        "script": ["src"],
        "link": ["href"],
        "video": ["src", "poster"],
        "audio": ["src"],
        "source": ["src"],
        "track": ["src"],
        "object": ["data"],
        "embed": ["src"],
    }

    def rewrite_srcset(val):
        candidates = []
        current = []
        paren_depth = 0
        quote_char = None
        raw_srcset = str(val)
        for index, char in enumerate(raw_srcset):
            if quote_char:
                current.append(char)
                if char == quote_char:
                    quote_char = None
                continue
            if char in ("'", '"'):
                quote_char = char
                current.append(char)
            elif char == "(":
                paren_depth += 1
                current.append(char)
            elif char == ")":
                paren_depth = max(0, paren_depth - 1)
                current.append(char)
            elif char == "," and paren_depth == 0:
                rest = raw_srcset[index + 1 :]
                next_non_space = rest.lstrip()
                before = "".join(current).rstrip()
                last_token = before.rsplit(None, 1)[-1] if before else ""
                is_descriptor = bool(
                    re.match(r"^\d+(?:\.\d+)?(?:w|x|h)$", last_token, re.IGNORECASE)
                )
                next_is_url = bool(
                    re.match(r"^(?:https?:|//|/|data:)", next_non_space, re.IGNORECASE)
                )
                if bool(rest[:1].isspace()) or (is_descriptor and next_is_url):
                    candidates.append("".join(current))
                    current = []
                else:
                    current.append(char)
            else:
                current.append(char)
        candidates.append("".join(current))

        new_srcset = []
        for item in candidates:
            parts = item.strip().split()
            if parts:
                parts[0] = make_proxy_url(parts[0], base_url)
                new_srcset.append(" ".join(parts))
        return ", ".join(new_srcset)

    for img in soup.find_all("img"):
        lazy_promoted = False
        for attr in IMG_LAZY_ATTRS:
            val = img.get(attr)
            if val and not val.startswith("data:") and "placeholder" not in val.lower():
                img["src"] = make_proxy_url(val, base_url)
                lazy_promoted = True
                break
        if not lazy_promoted and img.get("src"):
            img["src"] = make_proxy_url(img["src"], base_url)
        for sattr in IMG_SRCSET_ATTRS:
            if img.get(sattr):
                img[sattr] = rewrite_srcset(img[sattr])
        for bg_attr in IMG_BG_ATTRS:
            val = img.get(bg_attr)
            if val and not val.startswith("data:"):
                img["style"] = (
                    img.get("style") or ""
                ) + f";background-image:url({make_proxy_url(val, base_url)})"
        for rm in ["loading", "decoding"]:
            if img.get(rm):
                del img[rm]

    for source in soup.find_all("source"):
        for sattr in IMG_SRCSET_ATTRS:
            if source.get(sattr):
                source[sattr] = rewrite_srcset(source[sattr])

    for tag, attr_list in tags_attrs.items():
        for t in soup.find_all(tag):
            for attr in attr_list:
                if t.has_attr(attr):
                    t[attr] = make_proxy_url(t.get(attr), base_url)

    for meta in soup.find_all("meta"):
        if str(meta.get("http-equiv", "")).lower() == "content-security-policy":
            meta.decompose()
    for base in soup.find_all("base"):
        base.decompose()

    for meta in soup.find_all("meta"):
        if str(meta.get("http-equiv", "")).lower() != "refresh":
            continue
        content = str(meta.get("content", ""))
        match = re.match(r"(\s*\d+\s*;\s*url\s*=\s*)(.*)$", content, re.IGNORECASE)
        if match:
            meta["content"] = match.group(1) + make_proxy_url(
                match.group(2).strip(), base_url
            )

    for form in soup.find_all("form"):
        action = form.get("action") or page_url
        if str(action).strip().lower().startswith("javascript:"):
            continue
        action_url = abs_url(base_url, action)
        if not action_url or str(action_url).startswith(("data:", "#")):
            continue
        if not form.get("method"):
            form["method"] = "GET"
        form["action"] = "/go"
        form.append(
            soup.new_tag(
                "input",
                attrs={
                    "type": "hidden",
                    "name": "_proxy_target",
                    "value": str(action_url),
                },
            )
        )

    bg_url_pattern = re.compile(r"url\(([^)]+)\)")
    for elem in soup.find_all(style=True):
        style_val = elem.get("style", "")

        def repl(m):
            raw = m.group(1).strip("\"'")
            return f"url({make_proxy_url(raw, base_url)})"

        elem["style"] = bg_url_pattern.sub(repl, style_val)

    style_tag = soup.new_tag("style")
    style_tag.string = (
        "img{max-width:100%;height:auto;image-rendering:auto;}"
        "img[width][height]{height:auto;}"
    )
    if soup.head:
        soup.head.append(style_tag)
    else:
        soup.insert(0, style_tag)

    for a in soup.find_all("a", href=True):
        href = a.get("href")
        if not href:
            continue
        if href.startswith(("javascript:", "#", "mailto:", "tel:")):
            continue
        a["href"] = make_proxy_url(href, base_url)

    return soup


# ============================================================================
# 広告オーバーレイの乗っ取り解除
# ============================================================================
# $ をグループ内の空文字 alternative に置く。末尾に $ を付けると
# javascript:void(0) が「javascript:」の後で落ちる。
_VOID_HREF_RE = re.compile(r"^\s*(?:javascript:|#|$)", re.IGNORECASE)
_AD_HINT_RE = re.compile(
    r"(?:dplayer|关闭广告|MacPlayer|playbg|ad[-_]|leftd|rightd|duilian|lfimg|rtimg|closebox|close_btn)",
    re.IGNORECASE,
)
_CLOSE_HINT_RE = re.compile(r"(?:close|关闭|跳过|skip)", re.IGNORECASE)
# プロトコル相対（//host/x.m3u8）も拾う。スキームは push() 側で補完する。
_MEDIA_URL_RE = re.compile(
    r"""(?:https?:)?//[^"'\s<>\\)]+?\.(?:m3u8|mp4)[^"'\s<>\\)]*""", re.IGNORECASE
)
_URL_PARAM_RE = re.compile(r"""url=(["']?)(https?://[^"'&\s<>]+)\1""", re.IGNORECASE)
_MEDIA_PATH_RE = re.compile(r"\.(?:m3u8|mp4|m4v)(?:[?#]|$)", re.IGNORECASE)


def find_media_candidates(html_text, limit=8):
    """ページ内の埋め込みから m3u8/mp4 を拾う。JSONの \\/ エスケープも剥がす。"""
    if not html_text:
        return []
    text = html_text.replace("\\/", "/")
    found = []

    def push(raw):
        u = (raw or "").strip().strip("\"'").rstrip("\\,;)")
        if not u or len(u) > 2048:
            return
        # 実URL型の href 由来だと「...m3u8&jump=&t=」まで拾うので拡張子直後で切る
        m = re.match(r"(?i)^(.*\.(?:m3u8|mp4|m4v))&.*$", u)
        if m:
            u = m.group(1)
        if u.startswith("//"):
            u = "https:" + u
        try:
            p = urlparse(u)
        except Exception:
            return
        if p.scheme not in ("http", "https") or not host_is_public(p.hostname):
            return
        if os.path.splitext(p.path)[1].lower() not in (".m3u8", ".mp4", ".m4v"):
            return
        # 同じ配信元で末尾だけ違うものは捨てる
        if u in found or any(u.startswith(f) for f in found):
            return
        found.append(u)

    # iframe の url= パラメータ（広告ラッパー）を優先
    for m in _URL_PARAM_RE.finditer(text):
        push(m.group(2))
    for m in _MEDIA_URL_RE.finditer(text):
        push(m.group(0))
    found.sort(key=lambda u: 0 if ".m3u8" in u.lower() else 1)
    return found[:limit]


def _anchor_hint(a):
    """(ヒント文字列, img有無, 正規化style, テキスト先頭40字) を返す。"""
    img = a.find("img")
    style_norm = re.sub(r"\s+", "", (a.get("style") or "").lower())
    parts = [
        " ".join(a.get("class") or []),
        a.get("id") or "",
        a.get("onclick") or "",
        (img.get("src") or "") if img else "",
        (img.get("alt") or "") if img else "",
    ]
    blob = " ".join(p for p in parts if p)
    text = (a.get_text() or "").strip()[:40]
    return blob, bool(img), style_norm, text


def _near_video(el):
    """要素が <video> の子孫・近傍かどうか。"""
    try:
        if el.name == "video" or el.find("video"):
            return True
        p = el.parent
        for _ in range(4):
            if p is None or p.name in ("body", "html"):
                break
            if p.name == "video" or p.find("video"):
                return True
            p = p.parent
    except Exception:
        pass
    return False


def _href_media(href, base):
    """href に埋まったメディアURLを取り出す。無関係なリンクなら None。

    広告バナーは href に ?url=<m3u8> を抱えていることがあるので、
    javascript:void(0) 以外もここで拾う。
    """
    if not href:
        return None
    # rewrite_html_urls() 通過後は /go?url=... に包まれているので剥がす
    while True:
        p0 = urlparse(href)
        if p0.path.rstrip("/") != "/go":
            break
        inner = dict(parse_qsl(p0.query, keep_blank_values=True)).get("url")
        if not inner:
            break
        href = inner
    m = _URL_PARAM_RE.search(href)
    raw = m.group(2) if m else href.strip()
    if m is None and not _MEDIA_PATH_RE.search(raw):
        return None
    u = abs_url(base, raw)
    if not u:
        return None
    try:
        p = urlparse(str(u))
    except Exception:
        return None
    if p.scheme not in ("http", "https") or not host_is_public(p.hostname):
        return None
    if os.path.splitext(p.path)[1].lower() not in (".m3u8", ".mp4", ".m4v"):
        return None
    return str(u)


def unhijack_void_links(soup, base_url, html_text, max_links=20):
    """広告オーバーレイを「クリックしても遷移しない」対象として印を付ける。

    対象は5種:
      (a) href が javascript:/#/空 で、画像・全面固定・広告ヒントのいずれかを持つ
      (b) href 自体に ?url=<m3u8> やメディア直リンクを埋め込んだもの
      (c) ページ外ドメインへの実リンクで、全面覆い or 広告ヒントを持つもの
      (d) onclick 付きで position:absolute/fixed の覆い要素（a 以外）
      (e) 上記のどれでもなくても <video> の子孫・近傍にある乗っ取り要素

    ★ 必ず rewrite_html_urls() の後に呼ぶこと。前に呼ぶと href が
      未ラップのまま mark() で上書きされ、rewrite_html_urls() が
      後から /go?url= を二重に被せてしまう。
    """
    cands = find_media_candidates(html_text)
    primary = cands[0] if cands else None
    page_host = (urlparse(base_url).hostname or "").lower()
    touched = 0

    def mark(el, target):
        nonlocal touched
        is_anchor = el.name == "a"
        if target:
            proxy_href = make_proxy_url(target, base_url)
            if is_anchor:
                el["href"] = target if UNHIJACK_HREF == "upstream" else proxy_href
            el["data-relay-up"] = target
            el["data-relay-proxy"] = proxy_href
        el["data-relay-media"] = "1"
        if is_anchor:
            # a 以外は href/target/rel を持たない（div に付けても無害だが
            # DOM 的には余計なので、a のときだけ付ける）
            el["target"] = "_blank"
            el["rel"] = "noreferrer"
        touched += 1

    for a in soup.find_all("a", href=True):
        if touched >= max_links:
            break
        if a.has_attr("data-relay-media"):
            continue
        # 広告SDK対策で「タイトル検索」を割り当てた href 無しカードは
        # メディアパネルの横取り対象から外す（ID が無く候補も無いため）。
        if a.has_attr("data-relay-s") and not a.get("href"):
            continue
        href_attr = (a.get("href") or "").strip()
        is_void = bool(_VOID_HREF_RE.match(href_attr))
        own = None if is_void else _href_media(href_attr, base_url)
        blob, has_img, style_norm, text = _anchor_hint(a)
        covers = "position:absolute" in style_norm or "position:fixed" in style_norm
        adish = bool(_AD_HINT_RE.search(blob))
        near = _near_video(a)

        if is_void or own:
            if not (has_img or covers or adish or near):
                continue
        else:
            # 実URLの外部リンク = 広告の疑い。覆い or 広告ヒントを要求
            if not (covers or adish):
                continue
            try:
                hp = urlparse(str(abs_url(base_url, href_attr) or ""))
            except Exception:
                continue
            if hp.scheme not in ("http", "https"):
                continue
            if (hp.hostname or "").lower() == page_host:
                continue

        # 閉じるボタンは全面覆いでない限りクリックを残す
        if is_void and not covers and _CLOSE_HINT_RE.search(blob + " " + text):
            continue
        target = own or primary
        if not target and not covers and not near:
            continue
        mark(a, target)

    # onclick 付きの覆い要素（a 以外）
    for el in soup.find_all(attrs={"onclick": True}):
        if touched >= max_links:
            break
        if el.name == "a" or el.has_attr("data-relay-media"):
            continue
        style_norm = re.sub(r"\s+", "", (el.get("style") or "").lower())
        if "position:absolute" not in style_norm and "position:fixed" not in style_norm:
            continue
        full = "inset:0" in style_norm or (
            "width:100%" in style_norm and "height:100%" in style_norm
        )
        blob, has_img, _, _ = _anchor_hint(el)
        if not (full or has_img or _AD_HINT_RE.search(blob) or _near_video(el)):
            continue
        mark(el, primary)

    return cands, touched


# ============================================================================
# 広告SDK（jik.myace7604.buzz 系 maccms 亜種）の無効化
# ============================================================================
# 対象サイトはページ末尾に難読化JSを埋め込み、外部から広告SDK
# (/vh4/<id>) を読み込んでクリックを横取りし、動画を押すと広告ページを
# 別タブで開かせる。ここでは「SDKの配線」だけを外す。
# ★ プレイヤーの DOM（iframe / video / 左右の広告枠 .leftd .rightd）には
# 一切触らないので、広告枠を消したことで再生が壊れることはない。
_ADSDK_HOST_RE = re.compile(
    r"(?:yurtyrgygjk|awrehjgygjk|rdgfhggyqj)\.live", re.IGNORECASE
)
# 関数ソースを抱えた隠し div（直後の new Function が読む）
# 隠し div を eval するブート
# 外部ローダ（日時サブドメインで回転する /vh4/<id>）
# ローダの呼び出し
# 一覧 → 再生ページへの付け替え用
_VODDETAIL_ID_RE = re.compile(r"/voddetail/(\d+)/?")

_ADSDK_TITLE_ATTRS = ("title", "alt", "data-title")


def adsdk_detect(html_text):
    return bool(html_text) and bool(_ADSDK_HOST_RE.search(html_text))


def _adsdk_label(a):
    for attr in _ADSDK_TITLE_ATTRS:
        v = (a.get(attr) or "").strip()
        if v:
            return v
    img = a.find("img")
    if img is not None:
        for attr in _ADSDK_TITLE_ATTRS:
            v = (img.get(attr) or "").strip()
            if v:
                return v
    return (a.get_text() or "").strip()[:80]


def convert_promo_cards(soup, base_url):
    """本物そっくりの広告カード（item-box）を ID解決リンクへ変換する。

    判定は v10 と同じ: section.item-box 内のアンカーが全て void href
    で、かつ最低1つが onclick に openPage( を含むものだけ（/chu/ 実HTML
    で 120件中 広告40・本物80・混在0 を確認）。

    その40件のタイトルはサイト内検索で実在の動画がヒットする（広告枠
    が本物のタイトル・サムネを流用し、行き先だけ外部に差し替えたも
    の）。v11 ではブラウザ側で検索ページを開いたが、セッション付き
    だと検索URLが /chu/ 配下に回されて失敗した。v12 では:
      - 全アンカーの onclick（openPage）と target/rel を剥がす
      - href を /__relay/find?wd=<タイトル>&o=<元オリジン> に付け替え、
        クリック時にサーバー側が ID を解決して詳細へ 302 する
    ★ rewrite_html_urls() の後で呼ぶこと（付け替えた href が再び
      プロキシラップされないように）。
    タイトルが取れないカードは変換できないので、その場合だけ除去する。
    戻り値は変換（または除去）したカード数。
    """
    origin = ""
    try:
        bp = urlparse(base_url)
        if bp.scheme in ("http", "https") and bp.netloc:
            origin = f"{bp.scheme}://{bp.netloc}"
    except Exception:
        origin = ""
    if not origin:
        return 0
    converted = 0
    for box in soup.select("section.item-box"):
        anchors = box.find_all("a", href=True)
        if not anchors:
            continue
        if not all(_VOID_HREF_RE.match((a.get("href") or "").strip()) for a in anchors):
            continue
        if not any("openpage(" in (a.get("onclick") or "").lower() for a in anchors):
            continue
        # カード全体のタイトル（画像 alt が最も素直）
        box_label = ""
        img = box.find("img")
        if img is not None:
            box_label = (img.get("alt") or img.get("title") or "").strip()
        done = False
        for a in anchors:
            label = _adsdk_label(a) or box_label
            if not label:
                continue
            if a.has_attr("onclick"):
                del a["onclick"]
            if a.has_attr("target"):
                del a["target"]
            if a.has_attr("rel"):
                del a["rel"]
            a["href"] = (
                "/__relay/find?wd="
                + quote(label, safe="")
                + "&o="
                + quote(origin, safe="")
            )
            a["data-relay-find"] = "1"
            done = True
        if done:
            converted += 1
        else:
            # タイトル不明では解決へ繋げないので、広告カードとして除去
            li = box.find_parent("li")
            if li is not None and len(li.find_all("section", class_="item-box")) == 1:
                li.decompose()
            else:
                box.decompose()
            converted += 1
    return converted


def adsdk_fill_void_anchors(soup):
    """href の無い作品カードに「タイトル検索」を割り当てる。

    この亜種は新着一覧の href を JS 側で埋めるため、SDK を止めると
    サムネイルが無反応になる。ID は DOM に存在しないので、タイトルで
    /vodsearch/ へ逃がして実リンクに繋ぐ（GET で動くことを確認済み）。
    """
    filled = 0
    for a in soup.find_all("a"):
        if a.get("href"):
            continue
        if not (a.find("img") is not None or a.find_parent(class_="item-box")):
            continue
        label = _adsdk_label(a)
        if not label:
            continue
        a["data-relay-s"] = label
        if not a.get("role"):
            a["role"] = "link"
        filled += 1
    return filled


_ADSDK_SCRIPT = r"""
(function () {
  if (window.__relayAdOff) return;
  window.__relayAdOff = 1;

  // 1) 広告の別タブは、保護スクリプトの汎用ポップアップガード
  //    （POPUP_GUARD）が意図照合で封じる。ここで window.open を
  //    無条件に null へ潰すと正規の新規タブまで死ぬため、上書きしない。

  // 2) href を持たないカード（新着一覧）はタイトル -�索へ逃がす。
  //    実リンクが付いているカードは data-relay-s が無いので素通り。
  function searchUrl(t) {
    return '/vodsearch/-------------/?wd=' + encodeURIComponent(t);
  }
  function hit(e) {
    var el = e.target;
    if (!el || !el.closest) return null;
    var a = el.closest('a[data-relay-s]');
    if (!a) return null;
    // 実リンクがあるカードは素通り。href 無しと void href
    // （javascript: / # / 空）は「リンク未設定」として救済対象にする
    var h = (a.getAttribute('href') || '').trim();
    if (h && !/^(javascript:|#)/i.test(h)) return null;
    return a;
  }
  window.addEventListener('click', function (e) {
    if (e.__relayResumed) return;
    if (typeof e.button === 'number' && e.button !== 0) return;
    var a = hit(e);
    if (!a) return;
    var t = a.getAttribute('data-relay-s') || '';
    if (!t) return;
    e.preventDefault();
    e.stopImmediatePropagation();
    location.href = searchUrl(t);
  }, true);
})();
"""


# 同一オリジン（=プロキシオリジン）を指したままの iframe を /go へ送る保険。
# サーバ側の書き換えが漏れた動的挿入を取りこぼさない。
IFRAME_RELAY_JS = r"""
    (function () {
      function abs(u) { try { return new URL(u, location.href); } catch (e) { return null; } }

      function needsRelay(u) {
        if (!u || /^(about:|javascript:|data:|blob:)/i.test(u)) return false;
        var a = abs(u);
        if (!a || !/^https?:$/.test(a.protocol)) return false;
        return a.origin === location.origin && !/^\/go\b/.test(a.pathname);
      }

      function patch(f) {
        var u = f.getAttribute('src');
        if (!needsRelay(u)) return;
        f.setAttribute('src', '/go?url=' + encodeURIComponent(abs(u).href));
      }

      function scan(doc) {
        var list;
        try { list = doc.querySelectorAll('iframe'); } catch (e) { return; }
        list.forEach(function (f) {
          patch(f);
          var d = null;
          try { d = f.contentDocument; } catch (e) {}
          if (d) scan(d);
        });
      }

      new MutationObserver(function () { scan(document); })
        .observe(document.documentElement, { childList: true, subtree: true, attributes: true, attributeFilter: ['src'] });
      document.addEventListener('DOMContentLoaded', function () { scan(document); });
      setInterval(function () { scan(document); }, 1000);
    })();
    """


# ============ ルータ ============
@app.before_request
def _log_everything():
    if request.path.startswith("/__relay/"):
        return
    qs = request.query_string.decode("latin-1")
    log.info("REQ %s %s%s", request.method, request.path, ("?" + qs) if qs else "")


@app.route("/__relay/ping")
def relay_ping():
    log.info(
        "protect script loaded: top=%s base=%s path=%s u=%s",
        request.args.get("top"),
        request.args.get("b"),
        request.args.get("p"),
        request.args.get("u"),
    )
    return Response("", status=204)


@app.route("/__relay/protect.js")
def relay_protect_js():
    # 保護スクリプト本体。内容は起動中不変なので長めにキャッシュさせる。
    return Response(
        _PROTECT_JS,
        mimetype="text/javascript",
        headers={"Cache-Control": "public, max-age=86400"},
    )


@app.route("/__relay/popup_log", methods=["POST"])
def relay_popup_log():
    # ポップアップガード専用ログ。静音運用のため INFO で出す
    # （LOG_LEVEL=WARNING では表示されない）。
    payload = request.get_json(silent=True) or {}
    log.info(
        "popup-guard[%s] mode=%s top=%s url=%s page=%s %s",
        payload.get("kind") or "?",
        payload.get("mode") or "?",
        payload.get("top"),
        str(payload.get("url") or "")[:200],
        str(payload.get("page") or "")[:120],
        str(payload.get("info") or "")[:160],
    )
    return Response("", status=204)


_find_cache = {}
_find_cache_lock = threading.Lock()


def _find_detail_id(html_text, wd):
    """検索結果HTMLから、タイトルに最も合う /voddetail/ の ID を返す。"""
    if not html_text:
        return ""
    want = re.sub(r"\s+", "", wd or "")
    soup = BeautifulSoup(html_text, "lxml")

    def card_title(box):
        img = box.find("img")
        if img is not None:
            t = (img.get("alt") or img.get("title") or "").strip()
            if t:
                return t
        a = box.find("a", title=True)
        return (a.get("title") or "").strip() if a else ""

    # 1) タイトルが一致するカードを優先
    for box in soup.select("section.item-box"):
        t = re.sub(r"\s+", "", card_title(box))
        if t and want and (t in want or want in t):
            link = box.select_one("a[href*='/voddetail/']")
            if link is not None:
                m = _VODDETAIL_ID_RE.search(link.get("href") or "")
                if m:
                    return m.group(1)
    # 2) 最初の結果カード / 3) 最初の詳細アンカー
    link = soup.select_one("section.item-box a[href*='/voddetail/']")
    if link is None:
        link = soup.find("a", href=re.compile(r"/voddetail/\d+/"))
    if link is not None:
        m = _VODDETAIL_ID_RE.search(link.get("href") or "")
        if m:
            return m.group(1)
    # 4) タイトル出現位置の直後にある最初の ID
    if want:
        flat = re.sub(r"\s+", "", html_text)
        pos = flat.find(want)
        if pos != -1:
            m = _VODDETAIL_ID_RE.search(flat, pos)
            if m:
                return m.group(1)
    return ""


@app.route("/__relay/find")
def relay_find():
    """広告カードのタイトルから本物の詳細ページへ解決する。

    ブラウザ側で検索ページを開くと、セッション付きでは検索URLが
    /chu/ 配下に回されてスタートページ化するため（v11 の失敗）、
    ここでクッキー無しの素のセッションで検索し、最初の
    /voddetail/{id}/ を引いて /go へ 302 する。
    """
    import html as html_lib

    wd = (request.args.get("wd") or "").strip()
    origin = (request.args.get("o") or "").strip().rstrip("/")
    if not wd or not origin:
        return Response("bad request", status=400)
    try:
        op = urlparse(origin)
        if op.scheme not in ("http", "https") or not op.netloc:
            return Response("bad origin", status=400)
        host_ip = socket.gethostbyname(op.hostname or "")
        if not ALLOW_PRIVATE and not ipaddress.ip_address(host_ip).is_global:
            return Response("forbidden origin", status=403)
    except Exception:
        return Response("bad origin", status=400)

    cache_key = (origin, wd)
    with _find_cache_lock:
        cached = _find_cache.get(cache_key)
    if cached:
        return redirect(cached, code=302)

    search_url = origin + "/vodsearch/-------------/?wd=" + quote(wd, safe="")
    detail_url = ""
    tries = []

    def _fetch(label, use_requests=False, proxies="default"):
        kwargs = dict(
            impersonate=CF_IMPERSONATE,
            timeout=(4, 10),
            verify=UPSTREAM_VERIFY,
            accept_encoding=ACCEPT_ENCODING,
        )
        if proxies == "default":
            kwargs["proxies"] = upstream_proxy_map()
        elif proxies == "none":
            kwargs["proxies"] = {}
        try:
            if use_requests:
                r = requests.get(
                    search_url,
                    timeout=(4, 10),
                    verify=UPSTREAM_VERIFY,
                    proxies={"http": None, "https": None},
                )
            else:
                r = crequests.get(search_url, **kwargs)
        except Exception as exc:
            tries.append((label, type(exc).__name__))
            return ""
        tries.append((label, r.status_code))
        body = r.content or b""
        if not body:
            return ""
        return _find_detail_id(body.decode("utf-8", errors="replace"), wd)

    # 3経路を並列に投げ、最初に当たったものを採用する。
    # 直列だと1経路20秒×3で読み込みが止まって見えるため (main-50)。
    detail_id = ""
    pool = ThreadPoolExecutor(max_workers=3)
    try:
        futs = [
            pool.submit(_fetch, "warp"),
            pool.submit(_fetch, "direct", proxies="none"),
            pool.submit(_fetch, "requests", use_requests=True),
        ]
        try:
            for fut in as_completed(futs, timeout=15):
                try:
                    got = fut.result()
                except Exception:
                    got = ""
                if got:
                    detail_id = got
                    break
        except FuturesTimeout:
            pass
    finally:
        # 遅い経路の完了を待たずに返す (待つと並列化の意味が無い)
        pool.shutdown(wait=False)
    log.info("find: wd=%s -> id=%s tries=%s", wd[:40], detail_id or "-", tries)
    if detail_id:
        detail_url = f"{origin}/voddetail/{detail_id}/"

    if detail_url:
        go = ("/__relay/u_direct?u=" + quote(eng_b64e(detail_url), safe="")
              if globals().get("UNI_DIRECT_DETAIL")
              else "/go?url=" + quote(detail_url, safe=""))
        with _find_cache_lock:
            _find_cache[cache_key] = go
        return redirect(go, code=302)
    page = (
        "<!doctype html><meta charset='utf-8'>"
        "<title>見つかりませんでした</title>"
        f"<p>「{html_lib.escape(wd)}」は見つかりませんでした。</p>"
        f"<p><a href='/go?url={quote(search_url, safe='')}'>検索ページを開く</a></p>"
    )
    return Response(page, status=404, content_type="text/html; charset=utf-8")


@app.route("/__relay/clear", methods=["GET", "POST"])
def relay_clear():
    host = (request.args.get("host") or "").strip().lower()
    if host:
        drop_clearance(host)
    return Response("", status=204)


@app.route("/__relay/eng_base", methods=["GET", "POST"])
def relay_eng_base():
    if request.method == "GET":
        return jsonify({"base": ENG_BASE})
    raw = (
        request.form.get("base")
        or (request.get_json(silent=True) or {}).get("base")
        or ""
    )
    try:
        base = set_eng_base(raw)
    except ValueError:
        return jsonify({"error": "http(s) URL with a host is required"}), 400
    if request.form.get("base"):
        return redirect("/?eng_base=ok", code=303)
    return jsonify({"base": base})


@app.route("/__relay/status")
def relay_status():
    now = time.time()
    with _cf_lock:
        hosts = {
            h: {
                "age": round(now - e["ts"], 1),
                "ttl": e.get("ttl", CF_TTL),
                "source": e.get("source") or "?",
                "ua": e.get("ua") or "",
                "target": (e.get("fp") or {}).get("impersonate"),
                "cookies": sorted((e.get("cookies") or {}).keys()),
            }
            for h, e in _cf_store.items()
        }
        pending = {h: round(t - now, 1) for h, t in _cf_pending.items()}
        challenge = {h: round(now - t, 1) for h, t in _cf_challenge_at.items()}
    with _host_fail_lock:
        failing = {
            h: {"count": c, "age": round(now - ts, 1)}
            for h, (c, ts) in _host_fail_state.items()
            if now - ts <= HOST_FAIL_WINDOW
        }
    return jsonify(
        {
            "build": "main-55",
            "cf_impersonate": CF_IMPERSONATE,
            "accept_encoding": ACCEPT_ENCODING,
            "disable_sw": DISABLE_SW,
            "allow_private": ALLOW_PRIVATE,
            "popup_guard": POPUP_GUARD,
            "popup_guard_same_frame": POPUP_GUARD_SAME_FRAME,
            "popup_guard_block_void": POPUP_GUARD_BLOCK_VOID,
            "popup_guard_block_external": POPUP_GUARD_BLOCK_EXTERNAL,
            "promo_card_rescue": PROMO_CARD_RESCUE,
            "uni_player": UNI_PLAYER,
            "uni_direct_detail": globals().get("UNI_DIRECT_DETAIL", True),
            "eng_base": ENG_BASE,
            "popup_guard_allow_hosts": sorted(POPUP_GUARD_ALLOW_HOSTS),
            "connect_timeout": CONNECT_TIMEOUT,
            "degraded_connect_timeout": DEGRADED_CONNECT_TIMEOUT,
            "retry_attempts": RETRY_ATTEMPTS,
            "image_read_timeout": IMAGE_READ_TIMEOUT,
            "image_retry_attempts": RETRY_ATTEMPTS_IMAGE,
            "media_cache_item_max": MEDIA_CACHE_ITEM_MAX,
            "media_cache_max": MEDIA_CACHE_MAX_BYTES,
            "host_fallbacks": HOST_FALLBACKS,
            "failing_hosts": failing,
            "media_cache_items": len(_media_cache),
            "sessions": len(sessions),
            "cf_hosts": hosts,
            "cf_pending": pending,
            "cf_challenge": challenge,
            "impersonate_failed": sorted(_FP_IMPERSONATE_FAILED),
        }
    )


@app.route("/__relay/harvest", methods=["POST"])
def relay_harvest():
    payload = request.get_json(silent=True) or {}
    host = (payload.get("host") or "").strip().lower()
    ua = (payload.get("ua") or "").strip()
    cookies = payload.get("cookies") or {}
    raw_cookie = payload.get("raw") or ""
    raw_parsed = {}
    if raw_cookie:
        for part in str(raw_cookie).split(";"):
            if "=" in part:
                k, v = part.split("=", 1)
                k = k.strip()
                if k:
                    raw_parsed[k] = v.strip()
    merged = dict(raw_parsed)
    merged.update({str(k): str(v) for k, v in cookies.items()})
    if not host or not merged:
        return jsonify({"ok": False})

    sec_ch_ua = (request.headers.get("sec-ch-ua") or "").strip()
    fp = fp_from_ua(ua) or fp_from_ua(REAL_CHROME_UA)
    if sec_ch_ua:
        fp = dict(fp)
        fp["sec_ch_ua"] = sec_ch_ua
        m = (request.headers.get("sec-ch-ua-mobile") or "").strip()
        p = (request.headers.get("sec-ch-ua-platform") or "").strip()
        if m:
            fp["sec_ch_ua_mobile"] = m
        if p:
            fp["sec_ch_ua_platform"] = p

    clean = {
        str(k): str(v)
        for k, v in _clean_cookies(merged).items()
        if k
        and str(v) != ""
        and not str(k).startswith("relay_")
        and not str(k).startswith("__replit")
        and not _COOKIE_PREFIX_RE.match(str(k))
    }
    if not clean:
        return jsonify({"ok": False})

    # raw（document.cookie の全量）で来たときは置換扱い。
    # 消えたクッキーをストアから落とせるので、ログアウトが成立する。
    replace = bool(raw_cookie)
    store_clearance(host, clean, fp, "browser", BROWSER_CLEARANCE_TTL, replace=replace)
    log.debug(
        "harvested %d cookies for %s%s (ua=%s)",
        len(clean),
        host,
        " [replace]" if replace else "",
        (ua[:44] or "-"),
    )
    if "cf_clearance" in clean:
        log.info("harvest includes cf_clearance for %s", host)
    return jsonify({"ok": True, "count": len(clean)})


def upstream_cookie_header(user_sessions, host):
    try:
        pairs = []
        for cookie in user_sessions.http.cookies:
            if cookie.domain and not host.endswith(cookie.domain.lstrip(".")):
                continue
            pairs.append(f"{cookie.name}={cookie.value}")
        return "; ".join(pairs)
    except Exception:
        return ""


HOME_HTML = """
<!doctype html>
<html lang="ja">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>Web Relay — URLを開く</title>
  <style>
    :root { color-scheme: dark; --bg:#0a0d14; --panel:rgba(19,24,36,.88);
      --line:rgba(148,163,184,.16); --muted:#8d99ad; --text:#f4f7fb;
      --accent-strong:#4f83f1; --danger:#ff8f9a; --shadow:0 24px 70px rgba(0,0,0,.32); }
    * { box-sizing: border-box; }
    body { min-width:320px; min-height:100vh; margin:0; color:var(--text);
      background:
        radial-gradient(circle at 82% 0%, rgba(79,131,241,.18), transparent 33rem),
        radial-gradient(circle at 0% 55%, rgba(110,91,205,.12), transparent 28rem),
        var(--bg);
      font-family: Inter, ui-sans-serif, system-ui, -apple-system, BlinkMacSystemFont,
        "Segoe UI", "Hiragino Kaku Gothic ProN", "Yu Gothic", sans-serif; }
    .page { width:min(1080px, calc(100% - 40px)); margin:0 auto; padding:34px 0 64px; }
    .topbar { display:flex; align-items:center; justify-content:space-between; gap:20px; margin-bottom:68px; }
    .brand { display:inline-flex; align-items:center; gap:12px; font-size:16px; font-weight:750; }
    .brand-mark { display:grid; width:34px; height:34px; place-items:center;
      border:1px solid rgba(145,185,255,.42); border-radius:11px; color:#dce9ff;
      background:linear-gradient(145deg, rgba(102,155,255,.35), rgba(96,77,188,.35)); font-size:16px; }
    .topbar-note { color:var(--muted); font-size:12px; }
    .layout { display:grid; grid-template-columns:minmax(0,1.35fr) minmax(300px,.75fr); gap:22px; align-items:start; }
    .hero { border:1px solid var(--line); border-radius:24px;
      background:var(--panel); box-shadow:var(--shadow); }
    .hero { padding:clamp(26px,5vw,50px); }
    .eyebrow { display:inline-flex; align-items:center; gap:8px; color:#9fbded;
      font-size:12px; font-weight:700; letter-spacing:.1em; text-transform:uppercase; }
    .eyebrow::before { width:7px; height:7px; border-radius:50%; background:#70a9ff; content:""; }
    h1 { max-width:600px; margin:19px 0 12px; font-size:clamp(30px,5vw,48px); line-height:1.12; }
    .lead { max-width:560px; margin:0 0 34px; color:var(--muted); font-size:14px; line-height:1.8; }
    .field-label { display:block; margin-bottom:10px; color:#c4ccda; font-size:12px; font-weight:700; }
    .url-row { display:flex; gap:10px; padding:7px; border:1px solid rgba(154,183,235,.24);
      border-radius:16px; background:rgba(5,9,18,.66); }
    input { min-width:0; color:var(--text); border:0; outline:0; background:transparent; font:inherit; }
    .url-input { flex:1; width:100%; padding:12px 13px; font-size:14px; }
    input::placeholder { color:#657187; }
    .primary-button, .save-button { border:0; border-radius:11px; color:#fff;
      background:var(--accent-strong); font:inherit; font-size:13px; font-weight:750; cursor:pointer; }
    .primary-button { flex:0 0 auto; padding:0 22px; }
    .helper { display:flex; align-items:center; gap:7px; margin-top:12px; color:#748197; font-size:11px; }
    .helper-icon { display:inline-grid; width:16px; height:16px; place-items:center;
      border:1px solid #4a5871; border-radius:50%; font-size:10px; }
    .save-box { display:grid; grid-template-columns:minmax(0,1fr) auto; gap:10px;
      margin-top:36px; padding-top:25px; border-top:1px solid var(--line); }
    .save-title { grid-column:1 / -1; display:flex; align-items:center; gap:8px;
      margin-bottom:1px; color:#d9e1ef; font-size:13px; font-weight:700; }
    .name-input { width:100%; padding:12px 13px; border:1px solid var(--line);
      border-radius:11px; background:rgba(5,9,18,.46); font-size:13px; }
    .save-button { padding:0 16px; }
    .save-button:disabled { opacity:.45; cursor:not-allowed; }
    .sub-box { margin-top:30px; padding:16px 16px 12px; border:1px solid rgba(154,183,235,.2);
      border-radius:16px; background:rgba(5,9,18,.5); }
    .sub-head { display:flex; align-items:center; justify-content:space-between; gap:10px;
      margin-bottom:12px; }
    .sub-title { display:flex; align-items:center; gap:8px; color:#d3dcea;
      font-size:13px; font-weight:750; }
    .sub-badge { padding:3px 8px; border:1px solid rgba(255,190,120,.35); border-radius:999px;
      color:#ffca8a; background:rgba(255,170,80,.1); font-size:10px; font-weight:700; }
    .sub-form { display:grid; gap:10px; }
    .sub-pin { width:100%; padding:11px 13px; border:1px solid var(--line); border-radius:11px;
      background:rgba(5,9,18,.66); font-size:14px; letter-spacing:.22em; }
    .sub-params { display:flex; align-items:center; gap:8px; flex-wrap:wrap; }
    .sub-params label { display:flex; align-items:center; gap:6px; color:#8d99ad; font-size:12px; }
    .sub-params input { width:58px; padding:8px 9px; border:1px solid var(--line);
      border-radius:9px; background:rgba(5,9,18,.66); color:var(--text); font-size:13px; }
    .sub-button { margin-left:auto; padding:10px 18px; border:0; border-radius:10px; color:#fff;
      background:linear-gradient(145deg,#4f83f1,#6b5ccd); font:inherit; font-size:13px;
      font-weight:750; cursor:pointer; }
    .toast { position:fixed; right:22px; bottom:22px; padding:12px 15px; border-radius:12px;
      color:#e9f1ff; background:#18243a; font-size:12px; opacity:0; transition:opacity .2s; }
    .toast.show { opacity:1; }
    .toast.error { color:#ffd9dd; }
    @media (max-width:780px) {
      .page { width:min(100% - 28px, 560px); padding-top:22px; }
      .layout { grid-template-columns:1fr; } .topbar-note { display:none; }
    }
    @media (max-width:480px) {
      .url-row { display:grid; padding:6px; } .primary-button { min-height:44px; }
      .save-box { grid-template-columns:1fr; } .save-button { min-height:43px; }
      .sub-params { gap:6px; } .sub-button { width:100%; margin-left:0; min-height:43px; }
    }
  </style>
</head>
<body>
  <div class="page">
    <header class="topbar">
      <div class="brand"><span class="brand-mark">↗</span><span>Web Relay</span></div>
      <div class="topbar-note">好きなサイトを、すぐに開く</div>
    </header>
    <main class="layout">
      <section class="hero">
        <div class="eyebrow">Browse privately</div>
        <h1>見たいページのURLを<br>入力してください</h1>
        <p class="lead">URLを入力すると、Web Relayを経由してページを表示します。</p>
        <form class="url-form" action="/go" method="get">
          <label class="field-label" for="url">ウェブサイトのURL</label>
          <div class="url-row">
            <input class="url-input" id="url" name="url" type="text" placeholder="https://example.com" required>
            <button class="primary-button" type="submit">ページを開く →</button>
          </div>
          <div class="helper"><span class="helper-icon">i</span><span>https:// は省略して入力できます</span></div>
        </form>
      </section>
    </main>
  </div>
</body>
</html>
"""


# ============================================================================
# 外部サイトへのトップ遷移ブロック（サーバ側の受け皿）
# ============================================================================
# 保護スクリプト（popup-guard）はアンカー / window.open / location 遷移を
# ブラウザ側で止めるが、次の経路は JS では止められない:
#   * 同一サイトのリンク先がサーバ側で 302 して外部ランディングへ飛ぶ
#     （取得側がリダイレクトを追うため、画面だけ変なサイトになる）
#   * meta refresh / 保護スクリプトが効かない文書からの遷移
# そこで、ページ内から始まったトップレベル GET 遷移に限って、
# 「遷移先（またはリダイレクト到達先）ホストが、元のページとも
# リンク先とも無関係な外部ホスト」なら配信せずに止める。
# ホームの入力フォームから直接開いた場合は対象外（本人の明示入力）。
# ミラー族（数字だけ違うホスト）・サブドメイン・許可ホスト・
# ENG_BASE・ホスト退避先は同一サイト扱いで通す。


def _nav_host_skeleton(host):
    return re.sub(r"\d+", "", (host or "").lower())


def _nav_host_related(host, other):
    host = (host or "").lower()
    other = (other or "").lower()
    if not host or not other:
        return False
    if host == other:
        return True
    if host.endswith("." + other) or other.endswith("." + host):
        return True
    sk_h, sk_o = _nav_host_skeleton(host), _nav_host_skeleton(other)
    if sk_h and sk_h == sk_o and "." in sk_h and re.search(r"[a-z]", sk_h):
        return True
    if HOST_FALLBACKS.get(host) == other or HOST_FALLBACKS.get(other) == host:
        return True
    return False


def _nav_host_allowed(host, ref_host, target_host):
    host = (host or "").lower()
    if not host:
        return True
    if host in POPUP_GUARD_ALLOW_HOSTS:
        return True
    if host == "challenges.cloudflare.com":
        return True
    eng_host = (globals().get("_ENG_HOST") or "").lower()
    if eng_host and _nav_host_related(host, eng_host):
        return True
    return _nav_host_related(host, ref_host) or _nav_host_related(
        host, target_host
    )


def _actual_page_referer(incoming_referer, referer_page_url):
    """ページ内遷移の元ページURL。ホーム入力など明示入力では空を返す。

    Referer が /go?url=<元ページ> 形式、またはパス形式のページURLの
    ときだけ「ページ内から始まった遷移」とみなす。リレーのホーム
    （/）からの入力は、セッションに前のサイトが残っていても対象外。
    """
    try:
        parsed = urlparse(incoming_referer or "")
    except Exception:
        return ""
    if not parsed.netloc:
        return ""
    params = dict(parse_qsl(parsed.query, keep_blank_values=True))
    candidate = params.get("url", "")
    if candidate:
        cp = urlparse(candidate)
        if cp.scheme in ("http", "https") and cp.netloc:
            return candidate
    if parsed.path.startswith("/__relay/"):
        return ""
    if parsed.path not in ("", "/", "/go"):
        return referer_page_url or ""
    return ""


def _external_nav_blocked(dest_header, method, host, ref_host, target_host):
    """トップレベル GET 遷移が無関係な外部ホスト行きなら True。"""
    if not (POPUP_GUARD == "block" and POPUP_GUARD_BLOCK_EXTERNAL):
        return False
    if dest_header != "document" or method != "GET":
        return False
    if not ref_host:
        return False
    return not _nav_host_allowed(host, ref_host, target_host)


def _nav_recovery_url(ref_url, *candidate_urls):
    """ブロックした遷移から正しい遷移先を復元できる場合、そのURL。

    遷移先URL（またはリダイレクト到達先）のクエリに作品IDや
    タイトルが含まれていれば、元サイトの詳細ページ / タイトル解決
    (/__relay/find) へ寄せる。特定できなければ空（ブロック画面）。
    """
    try:
        ref = urlparse(ref_url or "")
        if ref.scheme not in ("http", "https") or not ref.netloc:
            return ""
        origin = f"{ref.scheme}://{ref.netloc}"
        seen = []

        def collect(url, depth=0):
            if not url or depth > 2 or url in seen:
                return {}
            seen.append(url)
            try:
                q = dict(parse_qsl(urlparse(url).query, keep_blank_values=True))
            except Exception:
                return {}
            out = dict(q)
            for key in ("url", "u", "target", "redirect", "next"):
                inner = q.get(key) or ""
                if inner.startswith(("http://", "https://")):
                    for k, v in collect(inner, depth + 1).items():
                        out.setdefault(k, v)
            return out

        params = {}
        for cand in candidate_urls:
            for k, v in collect(cand).items():
                params.setdefault(k.lower(), v)
        for key in ("vod_id", "vodid", "id", "vid"):
            val = str(params.get(key) or "").strip()
            if re.fullmatch(r"\d{1,12}", val):
                detail = f"{origin}/voddetail/{val}/"
                if detail not in candidate_urls:
                    return "/go?url=" + urllib.parse.quote(detail, safe="")
        for key in ("wd", "title", "name", "keyword", "q"):
            val = str(params.get(key) or "").strip()
            if 4 <= len(val) <= 100 and not val.startswith(("http://", "https://")):
                return (
                    "/__relay/find?wd="
                    + urllib.parse.quote(val, safe="")
                    + "&o="
                    + urllib.parse.quote(origin, safe="")
                )
    except Exception:
        pass
    return ""


def _external_nav_block_response(host):
    import html as _html

    safe_host = _html.escape(host or "")
    body = (
        "<!doctype html><html lang=\"ja\"><meta charset=\"utf-8\">"
        "<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\">"
        "<title>外部サイトへの遷移をブロックしました</title>"
        "<body style=\"font-family:system-ui,sans-serif;background:#0b0f17;"
        "color:#dde3ee;display:flex;align-items:center;justify-content:center;"
        "min-height:100vh;margin:0;padding:16px\">"
        "<div style=\"max-width:480px;text-align:center\">"
        "<p style=\"font-size:17px;font-weight:700\">"
        "外部サイトへの遷移をブロックしました</p>"
        f"<p style=\"color:#9fb0c7;font-size:13px;word-break:break-all\">{safe_host}</p>"
        "<p style=\"color:#9fb0c7;font-size:13px\">"
        "開きたいサイトは、リレーのホームからURLを直接入力してください。</p>"
        "<button onclick=\"history.back()\" style=\"padding:10px 18px;"
        "border:1px solid #2a3446;border-radius:9px;background:#131b2a;"
        "color:#dde3ee;font:inherit;cursor:pointer\">← 戻る</button>"
        "</div></body></html>"
    )
    return Response(
        body,
        status=200,
        content_type="text/html; charset=utf-8",
        headers=[("Cache-Control", "no-store")],
    )


def append_query_params(url, params):
    if not params:
        return url
    parsed = urlparse(url)
    query = parse_qsl(parsed.query, keep_blank_values=True)
    for key, values in params.items():
        for value in values:
            query.append((key, value))
    return urlunparse(parsed._replace(query=urlencode(query, doseq=True)))


@app.route("/go", methods=["GET", "POST"])
def redirect_form():
    query_target = request.args.get("_proxy_target") or request.args.get("url", "")
    if query_target and request.method == "POST":
        # ★ 本文は生のまま素通しする。先に request.form を触ると
        # multipart のストリームが消費され、get_data() が空になって
        # フィールド dict + 元の multipart Content-Type（boundary付き）
        # という壊れた組み合わせで上流へ送られていた。PHP 等は
        # フィールドを一切読めず、CSRF トークン欠落で 419 になる
        # （ログイン/登録の FormData POST で顕在化）。
        url = normalize_input_url(query_target)
        _auto_eng_base(url)
        raw_body = request.get_data(cache=True)
        if raw_body:
            return proxy(
                url,
                upstream_data=raw_body,
                upstream_content_type=request.headers.get("Content-Type"),
            )
        return proxy(url, upstream_data=b"")
    form_target = request.form.get("_proxy_target") or request.form.get("url", "")
    raw = query_target or form_target
    if not raw:
        return "URLが空です"
    url = normalize_input_url(raw)
    _auto_eng_base(url)
    values = request.args if request.method == "GET" else request.form
    forwarded = {}
    for key in values:
        if key == "_proxy_target" or (key == "url" and "_proxy_target" not in values):
            continue
        forwarded[key] = values.getlist(key)
    if request.method == "GET":
        return proxy(append_query_params(url, forwarded))

    if request.files:
        return proxy(
            url,
            upstream_data=request.get_data(cache=True),
            upstream_content_type=request.headers.get("Content-Type"),
        )

    encoded_form = urlencode(forwarded, doseq=True).encode("utf-8")
    return proxy(
        url,
        upstream_data=encoded_form,
        upstream_content_type="application/x-www-form-urlencoded",
    )


@app.route("/", defaults={"path": ""}, methods=["GET", "POST"])
@app.route(
    "/<path:path>", methods=["GET", "POST", "PUT", "PATCH", "DELETE", "OPTIONS", "HEAD"]
)
def proxy(path, upstream_data=None, upstream_content_type=None):
    if not path:
        qs = request.query_string.decode("latin-1")
        if request.args.get("_proxy_target") or request.args.get("url"):
            return redirect_form()
        # ★ CF は cUPMDTk="/?__cf_chl_tk=..." のような origin相対URLを使う。
        # 素通しすると HOME_HTML が返り、CFは違うレスポンスを掴んだまま
        # コンソールにも何も出さず静かに止まる。
        origin = session.get("proxy_target_origin") or ""
        # Fallback: try to recover origin from Referer if session lost it
        if not origin and request.headers.get("Referer"):
            ref = request.headers["Referer"]
            ref_parsed = urlparse(ref)
            ref_params = dict(parse_qsl(ref_parsed.query, keep_blank_values=True))
            ref_inner = ref_params.get("url", "")
            if ref_inner:
                rp = urlparse(ref_inner)
                if rp.scheme in ("http", "https") and rp.netloc:
                    origin = f"{rp.scheme}://{rp.netloc}"
        if qs and origin and re.search(r"__cf_chl", qs):
            log.info("cf token at root -> %s/?%s", origin, qs)
            return proxy(origin.rstrip("/") + "/?" + qs)
        return HOME_HTML

    incoming_referer = request.headers.get("Referer") or ""
    referer_page_url = original_page_url_from_referer(
        incoming_referer,
        proxy_host=request.host,
        original_origin=session.get("proxy_target_origin") or "",
    )

    path_style = request.path != "/go"
    parsed_path = urlparse(path)
    if parsed_path.scheme and parsed_path.scheme.lower() not in ("http", "https"):
        # about:blank 等
        log.info("non-http target: %s", path)
        return Response("", status=204)

    if not parsed_path.scheme:
        base = referer_page_url or (session.get("proxy_target_origin") or "")
        if base:
            # path-style リクエストはブラウザがリレーオリジンのルート基準で
            # 解決した絶対パス (例: ESモジュール import '/static/js/x.js')。
            # Referer のディレクトリ基準で urljoin すると
            # /static/js/static/js/x.js のように二重化して404になるため、
            # 常に上流オリジンのルート基準で解決する。
            _bp = urlparse(base)
            if _bp.scheme in ("http", "https") and _bp.netloc:
                parsed_path = urlparse(
                    urljoin(f"{_bp.scheme}://{_bp.netloc}/", "/" + path.lstrip("/"))
                )
            else:
                parsed_path = urlparse(urljoin(base, path))
        else:
            parsed_path = parsed_path._replace(scheme="https")

    if path_style and request.query_string and not parsed_path.query:
        parsed_path = parsed_path._replace(query=request.query_string.decode("latin-1"))

    if not parsed_path.netloc:
        return Response("", status=200)
    target_url = urlunparse(parsed_path)

    unwrapped = unwrap_double_proxy(target_url)
    if unwrapped != target_url:
        log.info("unwrap double-proxied target: %s -> %s", target_url, unwrapped)
        target_url = unwrapped
        parsed_path = urlparse(target_url)

    _normalized = _uni_normalize_play_url(target_url)
    if _normalized != target_url:
        log.info("uni: normalize doubled play url: %s -> %s", target_url, _normalized)
        target_url = _normalized
        parsed_path = urlparse(target_url)

    if path_style:
        log.info(
            "path-style: %s -> %s (ref=%s)",
            path,
            target_url,
            (incoming_referer or "-")[:70],
        )

    safe_target_url = encode_url(target_url)
    target_host = (parsed_path.hostname or "").lower()
    target_origin = f"{parsed_path.scheme}://{_idna_netloc(parsed_path)}"
    is_cf_internal = parsed_path.path.startswith("/cdn-cgi/")
    wants_range = bool(request.headers.get("Range"))
    ext = url_extension(target_url)
    incoming_accept = request.headers.get("Accept", "") or ""

    is_image = ext in _IMAGE_EXT or "image/" in incoming_accept

    stream_mode = (
        wants_range
        or ext in _STREAM_EXT
        or "video/" in incoming_accept
        or "audio/" in incoming_accept
    )

    # トップレベル遷移かどうか。Referer に url= が含まれるかで判定すると
    # サイト内リンク（Referer が /go?url=...）が全部 false になるので、
    # 「遷移先オリジン != Referer のページオリジン」で見る。
    dest_header = (request.headers.get("Sec-Fetch-Dest") or "").strip()
    referer_origin = ""
    if referer_page_url:
        rp = urlparse(referer_page_url)
        if rp.scheme in ("http", "https") and rp.netloc:
            referer_origin = f"{rp.scheme}://{rp.netloc}"
    is_top_document = dest_header == "document" and (
        not referer_origin or referer_origin != target_origin
    )

    # SSRF: トップレベル遷移だけプライベートアドレスを弾く。
    # サブリソースは上流が指すので素通し（画像・動画を壊さないため）。
    if (
        is_top_document
        and not ALLOW_PRIVATE
        and not is_cf_internal
        and not host_is_public(target_host)
    ):
        log.info("private target blocked: %s", safe_target_url)
        return Response(
            f"プライベートアドレスです: {target_host}\n"
            "許可するには ALLOW_PRIVATE=1 を設定してください。",
            status=502,
            content_type="text/plain; charset=utf-8",
            headers=[("Cache-Control", "no-store")],
        )

    # 統合プレイヤー: maccms10/8 再生ページURLは形で先行判定し、
    # 通常取得・ページ解析を待たずに統合プレイヤーへ即遷移する。
    # 「元のページで見る」を選んだ場合は _uni_skip の間だけ素通しする。
    if (
        UNI_PLAYER
        and UNI_PATTERN
        and request.method == "GET"
        and not wants_range
        and _uni_pattern_match(target_url)
        and not _uni_skipped(target_url)
    ):
        log.info("uni: pattern-first switch: %s", safe_target_url)
        return redirect(
            "/__relay/u_watch?u=" + urllib.parse.quote(eng_b64e(target_url), safe="")
        )

    # 詳細ページ行きのページ内遷移は、詳細を飛ばして再生へ直行する
    # (クライアント側で拾えなかった location 遷移・合成クリック用)。
    # ホームからの直接入力と u_direct からのフォールバックは素通し。
    if (
        UNI_PLAYER
        and UNI_DIRECT_DETAIL
        and request.method == "GET"
        and not wants_range
        and _uni_detail_id(target_url)
        and _actual_page_referer(incoming_referer, referer_page_url)
    ):
        log.info("uni: detail-direct switch: %s", safe_target_url)
        return redirect(
            "/__relay/u_direct?u="
            + urllib.parse.quote(eng_b64e(target_url), safe="")
        )

    # ページ内から始まった外部ホストへのトップ遷移は取得前に止める
    # （meta refresh や保護スクリプト回避の受け皿。直接入力は対象外）
    _nav_ref_url = _actual_page_referer(incoming_referer, referer_page_url)
    _nav_ref_host = (urlparse(_nav_ref_url).hostname or "").lower() if _nav_ref_url else ""
    if _external_nav_blocked(
        dest_header, request.method, target_host, _nav_ref_host, ""
    ):
        log.info(
            "external-nav-block (pre): %s -> %s", _nav_ref_host, target_host
        )
        _rec = _nav_recovery_url(_nav_ref_url, target_url)
        if _rec:
            log.info("external-nav-recover (pre): -> %s", _rec[:120])
            return redirect(_rec)
        return _external_nav_block_response(target_host)

    user_sessions = get_user_sessions()
    _gc_sessions()
    uid = session.get("uid") or ""

    cache_key = None
    if request.method == "GET" and not wants_range:
        cache_key = f"{uid}|{safe_target_url}"
        hit = media_cache_get(cache_key)
        if hit:
            return Response(
                hit["body"], status=200, headers=list(hit["h"]), direct_passthrough=True
            )

    inject_cf(user_sessions.fp, target_host)

    cf_fp = cf_fingerprint_for(target_host)
    if cf_fp:
        fp = cf_fp
        fp_source = "stored"
    else:
        fp = browser_fingerprint(request)
        fp_source = "browser" if fp else "static"
    if not fp:
        fp = {
            "ua": REAL_CHROME_UA,
            "impersonate": CF_IMPERSONATE,
            "sec_ch_ua": SEC_CH_UA,
            "sec_ch_ua_mobile": "?0",
            "sec_ch_ua_platform": '"Windows"',
        }
    impersonate = pick_impersonate(fp["impersonate"])

    page_url = referer_page_url
    page_parsed = urlparse(page_url) if page_url else None
    page_origin = (
        f"{page_parsed.scheme}://{page_parsed.netloc}"
        if page_parsed and page_parsed.scheme and page_parsed.netloc
        else session.get("proxy_page_origin", "")
    )
    if target_host == "challenges.cloudflare.com" or is_cf_internal:
        if not page_origin:
            page_origin = session.get("proxy_target_origin", "")
        if not page_url and page_origin:
            page_url = page_origin + "/"

    headers = {
        "Referer": encode_url(page_url) if page_url else safe_target_url,
        "Accept": incoming_accept or "*/*",
    }
    headers.update(
        sec_fetch_headers(request.headers, target_url, target_host, page_url)
    )
    if request.headers.get("Upgrade-Insecure-Requests"):
        headers["Upgrade-Insecure-Requests"] = request.headers[
            "Upgrade-Insecure-Requests"
        ]

    headers["User-Agent"] = fp["ua"]
    if fp.get("sec_ch_ua"):
        headers["sec-ch-ua"] = fp["sec_ch_ua"]
    if fp.get("sec_ch_ua_mobile"):
        headers["sec-ch-ua-mobile"] = fp["sec_ch_ua_mobile"]
    if fp.get("sec_ch_ua_platform"):
        headers["sec-ch-ua-platform"] = fp["sec_ch_ua_platform"]

    # ★ ブラウザから来た Cookie をホスト名前空間で剥がして転送する。
    # ハーベスト経由だと 400ms 遅れて初回リクエストに間に合わない。
    incoming_cookie = request.headers.get("Cookie") or ""
    cookie_header = build_cookie_header(target_host, incoming_cookie)
    if cookie_header:
        headers["Cookie"] = cookie_header
    headers = finalize_headers(headers)

    try:
        upstream_method = (
            request.method
            if request.method
            in ("GET", "POST", "PUT", "PATCH", "DELETE", "OPTIONS", "HEAD")
            else "GET"
        )
        if upstream_method in ("GET", "HEAD", "OPTIONS"):
            upstream_data = None
        elif upstream_data is None:
            upstream_data = request.get_data(cache=True)

        request_content_type = upstream_content_type or request.headers.get(
            "Content-Type"
        )
        if request_content_type:
            headers["Content-Type"] = request_content_type
        for header_name in (
            "Range",
            "If-Range",
            "If-None-Match",
            "If-Modified-Since",
            "Accept-Charset",
            "X-Requested-With",
        ):
            value = request.headers.get(header_name)
            if value:
                headers[header_name] = value

        auth_header = request.headers.get("Authorization")
        if auth_header and target_origin in user_sessions.auth_origins:
            headers["Authorization"] = auth_header

        if request.headers.get("Origin"):
            headers["Origin"] = page_origin or target_origin

        # Forward end-to-end custom headers (verification / CSRF tokens
        # etc.). The old whitelist-only forwarding silently dropped any
        # header the page's JS added to fetch/XHR -- e.g. a token header
        # on a POST like /__v_grant, which the upstream then rejects
        # with 403. Hop-by-hop, relay-generated and front-proxy headers
        # stay excluded; everything already set above wins.
        _skip_custom = {
            "host", "cookie", "content-length", "connection", "keep-alive",
            "transfer-encoding", "te", "trailer", "upgrade", "via",
            "accept-encoding", "referer", "accept", "origin", "user-agent",
            "content-type", "range", "if-range", "if-none-match",
            "if-modified-since", "accept-charset", "x-requested-with",
            "authorization", "upgrade-insecure-requests", "forwarded",
        }
        _have = {k.lower() for k in headers}
        for _hn, _hv in request.headers.items():
            _lk = _hn.lower()
            if (
                _lk in _skip_custom
                or _lk in _have
                or _lk.startswith("sec-")
                or _lk.startswith("x-forwarded-")
                or _lk.startswith("x-relay")
                or _lk.startswith("relay-")
                or _lk.startswith("cf-")
            ):
                continue
            headers[_hn] = _hv

        headers = finalize_headers(headers)  # ← 追加（この位置）

        if stream_mode:
            timeout = (15, 105)
        elif is_image:
            timeout = (CONNECT_TIMEOUT, IMAGE_READ_TIMEOUT)
        else:
            timeout = 25

        resp = do_request(
            user_sessions,
            upstream_method,
            safe_target_url,
            headers,
            upstream_data,
            timeout,
            stream_mode,
            impersonate,
        )
        extract_and_store_clearance_from_resp(resp, target_host, fp)

        if resp.status_code == 401:
            user_sessions.auth_origins.add(target_origin)

        is_document = (
            request.headers.get("Sec-Fetch-Dest") or ""
        ) == "document" or "text/html" in incoming_accept
        if is_document:
            retry_delays = (0.25,)
        elif time.time() < _cf_pending.get(target_host, 0):
            retry_delays = (0.4, 1.0, 2.0, 3.0)
        else:
            retry_delays = (0.3, 0.9)

        is_challenge = looks_like_cf(resp)
        if is_challenge:
            log.info(
                "cf 403 hit: %s (fp=%s target=%s doc=%s)",
                safe_target_url,
                fp_source,
                impersonate,
                is_document,
            )
            for attempt, delay in enumerate(retry_delays, 1):
                got = ensure_cf_clearance(target_host, safe_target_url)
                if not got:
                    time.sleep(delay)
                try:
                    resp.close()
                except Exception:
                    pass
                inject_cf(user_sessions.fp, target_host)
                cf_fp = cf_fingerprint_for(target_host)
                if cf_fp:
                    fp = cf_fp
                    impersonate = pick_impersonate(fp["impersonate"])
                    headers["User-Agent"] = fp["ua"]
                    if fp.get("sec_ch_ua"):
                        headers["sec-ch-ua"] = fp["sec_ch_ua"]
                    if fp.get("sec_ch_ua_mobile"):
                        headers["sec-ch-ua-mobile"] = fp["sec_ch_ua_mobile"]
                    if fp.get("sec_ch_ua_platform"):
                        headers["sec-ch-ua-platform"] = fp["sec_ch_ua_platform"]
                cookie_header = build_cookie_header(target_host, incoming_cookie)
                if cookie_header:
                    headers["Cookie"] = cookie_header
                headers = finalize_headers(headers)
                resp = do_request(
                    user_sessions,
                    upstream_method,
                    safe_target_url,
                    headers,
                    upstream_data,
                    timeout,
                    stream_mode,
                    impersonate,
                )
                log.info(
                    "cf retry %d/%d: %s -> %s",
                    attempt,
                    len(retry_delays),
                    safe_target_url,
                    resp.status_code,
                )
                if not looks_like_cf(resp):
                    break
            is_challenge = looks_like_cf(resp)
            extract_and_store_clearance_from_resp(resp, target_host, fp)

        if not is_challenge:
            _cf_pending.pop(target_host, None)
            _cf_loop_count.pop(target_host, None)

        r = resp
        content_type = r.headers.get("Content-Type", "") or ""
        mime_hint = mimetypes.guess_type(clean_url_for_mime(target_url))[0]
        effective_url = str(r.url or target_url)

        # 同一サイトのリンク先がサーバ側リダイレクトで外部へ飛んだ場合も
        # 配信しない（JS の popup-guard では止められない経路）
        _eff_host = (urlparse(effective_url).hostname or "").lower()
        if _eff_host and _external_nav_blocked(
            dest_header, request.method, _eff_host, _nav_ref_host, target_host
        ):
            log.info(
                "external-nav-block (redirect): %s -> %s -> %s",
                _nav_ref_host,
                target_host,
                _eff_host,
            )
            try:
                r.close()
            except Exception:
                pass
            _rec = _nav_recovery_url(_nav_ref_url, target_url, effective_url)
            if _rec:
                log.info("external-nav-recover (redirect): -> %s", _rec[:120])
                return redirect(_rec)
            return _external_nav_block_response(_eff_host)

        is_html_response = "html" in content_type.lower() or mime_hint in (
            "text/html",
            "application/xhtml+xml",
        )
        # ★ Content-Type が text/html でも、API 応答（暗号化 base64 等）を
        # HTML として書き換えると本文が壊れる（decrypt/parse failed）。
        # リクエスト側が HTML を期待している場合だけ HTML 処理する:
        # 文書/iframe 遷移、Accept に text/html、または .html 断片取得。
        _dest = (request.headers.get("Sec-Fetch-Dest") or "").strip()
        _mime_html = mime_hint in ("text/html", "application/xhtml+xml")
        if _dest in ("document", "iframe", "frame"):
            _req_wants_html = True
        elif _dest == "empty":
            _req_wants_html = "text/html" in incoming_accept or _mime_html
        elif _dest:
            _req_wants_html = False
        else:
            _req_wants_html = "text/html" in incoming_accept or _mime_html
        expects_html = (
            mime_hint in (None, "text/html", "application/xhtml+xml")
            and _req_wants_html
        )

        log.info(
            "dispatch: %s ct=%s mime=%s html=%s exp_html=%s cf_internal=%s status=%s",
            safe_target_url,
            (content_type or "-")[:60],
            mime_hint,
            is_html_response,
            expects_html,
            is_cf_internal,
            r.status_code,
        )

        # ============ チャレンジHTML ============
        if is_challenge and is_html_response and expects_html:
            entry = cf_entry_for(target_host)
            if not entry or (time.time() - entry["ts"]) > 60:
                invalidate_cf(target_host)
            _cf_challenge_at[target_host] = time.time()

            session["proxy_target_origin"] = target_origin
            session["proxy_page_origin"] = target_origin
            session.modified = True

            body, _ = materialize_body(r, stream_mode)
            enc = guess_charset_from_bytes(body, r.headers)
            try:
                html = body.decode(enc, errors="replace")
            except LookupError:
                html = body.decode("utf-8", errors="replace")

            soup = BeautifulSoup(html, "lxml")

            # ★ CSPメタを外し nonce を回収して自分のスクリプトに付ける
            nonce = None
            for meta in soup.find_all("meta"):
                if str(meta.get("http-equiv", "")).lower() == "content-security-policy":
                    m = re.search(
                        r"'nonce-([A-Za-z0-9+/_=\-]+)'", str(meta.get("content") or "")
                    )
                    if m and not nonce:
                        nonce = m.group(1)
                    meta.decompose()

            soup = rewrite_html_urls(soup, safe_target_url)
            attach_protect_script(
                soup, safe_target_url, is_challenge=True, is_top_doc=True, nonce=nonce
            )
            body_out = str(soup).encode("utf-8")

            hdrs = [
                (k, v)
                for k, v in r.headers.items()
                if k.lower()
                not in {
                    "transfer-encoding",
                    "connection",
                    "content-security-policy",
                    "strict-transport-security",
                    "content-length",
                    "content-encoding",
                    "cache-control",
                    "expires",
                    "age",
                    "set-cookie",
                    "content-type",
                }
            ]
            hdrs.extend(response_set_cookie_headers(r))
            hdrs = fixup_response_headers(hdrs, effective_url)
            hdrs.append(("Content-Type", "text/html; charset=utf-8"))
            hdrs.append(
                ("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
            )
            hdrs.append(("Pragma", "no-cache"))
            _cf_pending[target_host] = time.time() + 25
            n = _cf_loop_count.get(target_host, 0) + 1
            _cf_loop_count[target_host] = n
            if n % 3 == 0:
                log.warning(
                    "cf challenge loop: %s が %d 回連続。/__relay/status を確認",
                    target_host,
                    n,
                )
            log.info(
                "cf challenge passthrough: %s (%s)", safe_target_url, r.status_code
            )
            return Response(body_out, status=r.status_code, headers=hdrs)

        # ============ CFチャレンジ内部 (/cdn-cgi/ および Turnstile) ============
        is_cf_or_turnstile = (
            is_cf_internal
            or target_host == "challenges.cloudflare.com"
            or "challenge-platform" in parsed_path.path
        )
        if is_cf_or_turnstile and "html" in (content_type or "").lower():
            ci_body, _ = materialize_body(r, stream_mode)
            ci_text = ci_body.decode("utf-8", errors="replace")
            m = re.search(r"""nonce=["']([^"']+)["']""", ci_text)
            ci_nonce = m.group(1) if m else None
            ci_body = inject_markup_raw(
                ci_body, protect_markup(safe_target_url, nonce=ci_nonce)
            )
            ci_headers = [
                (k, v)
                for k, v in r.headers.items()
                if k.lower()
                not in {
                    "transfer-encoding",
                    "connection",
                    "content-security-policy",
                    "strict-transport-security",
                    "set-cookie",
                    "content-length",
                    "content-encoding",
                    "content-type",
                    "x-frame-options",
                    "cache-control",
                    "expires",
                    "age",
                }
            ]
            ci_headers.extend(response_set_cookie_headers(r))
            ci_headers.append(("Cache-Control", "no-store"))
            log.info(
                "cf internal passthrough+patch: %s (%d bytes)",
                safe_target_url,
                len(ci_body),
            )
            return Response(
                ci_body,
                status=r.status_code,
                content_type="text/html; charset=utf-8",
                headers=ci_headers,
            )

        # =============================== HTML ===============================
        if is_html_response and expects_html:
            effective_parsed = urlparse(effective_url)

            # ★ Second-pass: HTTP 200 challenge detection (Turnstile)
            # The initial looks_like_cf() couldn't check the body for 200 responses.
            # Materialize early to detect managed challenges hidden behind 200.
            if not is_challenge and r.status_code == 200 and r.headers.get("cf-ray"):
                _pre_body, _ = materialize_body(r, stream_mode)
                stream_mode = False  # body is fully read now
                if looks_like_cf(r, body_hint=_pre_body):
                    is_challenge = True
                    log.info(
                        "cf 200 challenge detected (second-pass): %s",
                        safe_target_url,
                    )
                    # Process as challenge page (same as the 403/503 path above)
                    entry = cf_entry_for(target_host)
                    if not entry or (time.time() - entry["ts"]) > 60:
                        invalidate_cf(target_host)
                    _cf_challenge_at[target_host] = time.time()

                    session["proxy_target_origin"] = target_origin
                    session["proxy_page_origin"] = target_origin
                    session.modified = True

                    enc = guess_charset_from_bytes(_pre_body, r.headers)
                    try:
                        html = _pre_body.decode(enc, errors="replace")
                    except LookupError:
                        html = _pre_body.decode("utf-8", errors="replace")
                    soup = BeautifulSoup(html, "lxml")
                    nonce = None
                    for meta in soup.find_all("meta"):
                        if (
                            str(meta.get("http-equiv", "")).lower()
                            == "content-security-policy"
                        ):
                            m = re.search(
                                r"'nonce-([A-Za-z0-9+/_=\-]+)'",
                                str(meta.get("content") or ""),
                            )
                            if m and not nonce:
                                nonce = m.group(1)
                            meta.decompose()
                    soup = rewrite_html_urls(soup, safe_target_url)
                    attach_protect_script(
                        soup,
                        safe_target_url,
                        is_challenge=True,
                        is_top_doc=True,
                        nonce=nonce,
                    )
                    body_out = str(soup).encode("utf-8")
                    hdrs = [
                        (k, v)
                        for k, v in r.headers.items()
                        if k.lower()
                        not in {
                            "transfer-encoding",
                            "connection",
                            "content-security-policy",
                            "strict-transport-security",
                            "content-length",
                            "content-encoding",
                            "cache-control",
                            "expires",
                            "age",
                            "set-cookie",
                            "content-type",
                        }
                    ]
                    hdrs.extend(response_set_cookie_headers(r))
                    hdrs = fixup_response_headers(hdrs, effective_url)
                    hdrs.append(("Content-Type", "text/html; charset=utf-8"))
                    hdrs.append(
                        (
                            "Cache-Control",
                            "no-store, no-cache, must-revalidate, max-age=0",
                        )
                    )
                    hdrs.append(("Pragma", "no-cache"))
                    _cf_pending[target_host] = time.time() + 25
                    n = _cf_loop_count.get(target_host, 0) + 1
                    _cf_loop_count[target_host] = n
                    log.info("cf 200 challenge passthrough: %s", safe_target_url)
                    return Response(body_out, status=r.status_code, headers=hdrs)

            if is_top_document:
                session["proxy_target_origin"] = (
                    f"{effective_parsed.scheme}://{effective_parsed.netloc}"
                )
                session["proxy_page_origin"] = session["proxy_target_origin"]
            session["proxy_last_url"] = effective_url
            session.modified = True

            html_headers = fixup_response_headers(
                response_set_cookie_headers(r), effective_url
            )
            html_headers.append(("Cache-Control", "private, max-age=30"))

            if request.method == "HEAD":
                head_headers = [
                    (k, v)
                    for k, v in r.headers.items()
                    if k.lower()
                    not in {
                        "transfer-encoding",
                        "connection",
                        "content-security-policy",
                        "strict-transport-security",
                        "set-cookie",
                        "content-length",
                    }
                ]
                head_headers.extend(html_headers)
                return Response(b"", status=r.status_code, headers=head_headers)

            body, _ = materialize_body(r, stream_mode)
            encoding = detect_encoding_from(body, r.headers)
            try:
                html = body.decode(encoding, errors="replace")
            except LookupError:
                html = body.decode("utf-8", errors="replace")

            # ★ HTML断片 (fetch/XHR で取って innerHTML に入れる部品)。
            # 断片内の相対URLは断片自身の場所ではなくホスト文書の
            # <base> 基準で解決されるのがブラウザ仕様。protect.js が
            # X-Relay-Doc-Base でその基準を渡してくるので、それで書き換える。
            # protectスクリプトやホームボタン等の注入もしない
            # (断片に混ざると二重実行・DOM汚染になる)。
            if dest_header == "empty":
                frag_base = (request.headers.get("X-Relay-Doc-Base") or "").strip()
                if not frag_base.startswith(("http://", "https://")):
                    frag_base = referer_page_url or effective_url
                frag_soup = BeautifulSoup(html, "lxml")
                for style_el in frag_soup.find_all("style"):
                    css_text = style_el.get_text()
                    if css_text and ("url(" in css_text or "@import" in css_text):
                        style_el.clear()
                        style_el.append(rewrite_css_urls(css_text, frag_base))
                frag_soup = rewrite_html_urls(frag_soup, frag_base)
                log.info(
                    "fragment html: %s base=%s", safe_target_url, frag_base[:80]
                )
                frag_headers = [
                    (k, v) for k, v in html_headers
                    if k.lower() != "cache-control"
                ]
                frag_headers.append(("Cache-Control", "no-store"))
                return Response(
                    str(frag_soup),
                    status=r.status_code,
                    content_type="text/html; charset=utf-8",
                    headers=frag_headers,
                )

            # ★ 広告SDK の配線を外す（プレイヤーDOMには触らない）
            adsdk_site = adsdk_detect(html)

            soup = BeautifulSoup(html, "lxml")

            for style_el in soup.find_all("style"):
                css_text = style_el.get_text()
                if css_text and ("url(" in css_text or "@import" in css_text):
                    style_el.clear()
                    style_el.append(rewrite_css_urls(css_text, effective_url))

            css_links = soup.find_all("link", rel=lambda v: v and "stylesheet" in v)
            if css_links:
                css_urls = []
                css_link_map = {}
                for link in css_links:
                    href = link.get("href")
                    if href:
                        css_url = encode_url(abs_url(effective_url, href))
                        css_urls.append(css_url)
                        css_link_map[css_url] = link

                if css_urls:
                    try:
                        css_results = process_css_links(
                            css_urls, headers, cf_cookies_for(target_host), impersonate
                        )
                        for css_result in css_results:
                            link = css_link_map.get(css_result["url"])
                            if not link:
                                continue
                            if link.has_attr("integrity"):
                                del link["integrity"]
                            if css_result["content"] and css_result["should_inline"]:
                                style = soup.new_tag("style")
                                if link.get("media"):
                                    style["media"] = link["media"]
                                if link.has_attr("disabled"):
                                    style["disabled"] = link["disabled"]
                                style.string = css_result["content"]
                                link.replace_with(style)
                            else:
                                link["href"] = make_proxy_url(
                                    css_result["url"], effective_url
                                )
                    except Exception:
                        log.debug("css pipeline failed", exc_info=True)
                        for link in css_links:
                            href = link.get("href")
                            if href:
                                if link.has_attr("integrity"):
                                    del link["integrity"]
                                link["href"] = make_proxy_url(
                                    abs_url(effective_url, href), effective_url
                                )

            # ★ 再生ページへの付け替え / href 無しカードの救済は
            # rewrite_html_urls() より前（href が素のうち）に行う。
            promo_converted = 0
            if adsdk_site:
                filled = adsdk_fill_void_anchors(soup)
                if filled:
                    log.info(
                        "adsdk: href 無しカード %d 件を検索リンク化 (%s)",
                        filled,
                        effective_url,
                    )

            attach_protect_script(soup, effective_url, is_top_doc=is_top_document)
            soup = rewrite_html_urls(soup, effective_url)

            if adsdk_site:
                adsdk_node = soup.new_tag("script")
                adsdk_node.string = _ADSDK_SCRIPT
                if soup.body:
                    soup.body.append(adsdk_node)
                elif soup.head:
                    soup.head.append(adsdk_node)
                else:
                    soup.append(adsdk_node)

            iframe_guard = soup.new_tag("script")
            iframe_guard.string = IFRAME_RELAY_JS
            if soup.body:
                soup.body.append(iframe_guard)
            elif soup.head:
                soup.head.append(iframe_guard)

            # ★ 必ず rewrite_html_urls() の後で呼ぶ。href はこの時点で
            # /go?url=... にラップ済みで、_href_media() が内側を剥がして
            # 判定する。順序を入れ替えると mark() の href 上書きと競合し、
            # /go?url=/go?url=... の二重ラップになる。
            # 広告カードの ID解決リンク化も rewrite の後（付け替えた
            # /__relay/find href が再ラップされないように）。
            if PROMO_CARD_RESCUE:
                try:
                    promo_converted = convert_promo_cards(soup, effective_url)
                    if promo_converted:
                        log.info(
                            "promo: 広告カード %d 件をID解決リンクへ変換 (%s)",
                            promo_converted,
                            effective_url,
                        )
                except Exception:
                    log.debug("promo convert failed", exc_info=True)
            if UNHIJACK_VOID:
                try:
                    cands, touched = unhijack_void_links(soup, effective_url, html)
                    if cands or touched:
                        log.info(
                            "unhijack: %d url(s), %d void link(s) fixed (%s)",
                            len(cands),
                            touched,
                            UNHIJACK_HREF,
                        )
                        log.debug("unhijack candidates: %s", cands)
                    else:
                        log.info("unhijack: メディア候補なし (%s)", effective_url)
                except Exception:
                    log.warning("unhijack failed", exc_info=True)

            home_button = soup.new_tag("script")
            home_button.string = """
            (function () {
            function install() {
            if (document.getElementById('__relay_home')) return;
            var a = document.createElement('a');
            a.id = '__relay_home';
            a.href = '/';
            a.textContent = '\\u2302';
            a.title = 'ホーム（お気に入り）';
            a.setAttribute('style', [
            'position:fixed','right:14px','bottom:14px','z-index:2147483000',
            'width:40px','height:40px','line-height:40px','text-align:center',
            'border-radius:50%','font-size:19px','font-family:sans-serif',
            'color:#fff','background:rgba(24,32,52,.82)',
            'border:1px solid rgba(140,180,255,.45)',
            'box-shadow:0 6px 18px rgba(0,0,0,.35)',
            'text-decoration:none','opacity:.5','transition:opacity .15s'
            ].join(';'));
            a.addEventListener('mouseenter', function () { a.style.opacity = '1'; });
            a.addEventListener('mouseleave', function () { a.style.opacity = '.5'; });
            document.body.appendChild(a);
            }
            if (document.readyState === 'loading') {
            document.addEventListener('DOMContentLoaded', install);
            } else { install(); }
            })();
            """
            if soup.body:
                soup.body.append(home_button)
            elif soup.head:
                soup.head.append(home_button)

            next_page_url = detect_next_page_url(soup, effective_url)
            if next_page_url:
                prefetch_script = soup.new_tag("script")
                proxy_next_url = make_proxy_url(next_page_url, effective_url)
                prefetch_script.string = f"""
                (function() {{
                    try {{
                        var link = document.createElement('link');
                        link.rel = 'prefetch';
                        link.href = '{proxy_next_url}';
                        document.head.appendChild(link);
                    }} catch(e) {{}}
                    if (window.requestIdleCallback) {{
                        requestIdleCallback(function() {{
                            fetch('{proxy_next_url}', {{mode: 'no-cors'}}).catch(function() {{}});
                        }});
                    }} else {{
                        setTimeout(function() {{
                            fetch('{proxy_next_url}', {{mode: 'no-cors'}}).catch(function() {{}});
                        }}, 2000);
                    }}
                }})();
                """
                if soup.head:
                    soup.head.append(prefetch_script)
                elif soup.body:
                    soup.body.append(prefetch_script)
                else:
                    soup.append(prefetch_script)

            # 統合プレイヤー: 再生ページで元の配信が死んでいたら
            # sub 方式の解決に自動で切り替える（対象ページ以外は無干渉）
            if UNI_PLAYER and is_top_document and request.method == "GET":
                uni_resp = _uni_maybe_switch(html, effective_url)
                if uni_resp is not None:
                    return uni_resp
                if UNI_BUTTON and _uni_is_play_page(html):
                    try:
                        _uni_add_button(soup, effective_url)
                    except Exception:
                        pass

            return Response(
                str(soup), content_type="text/html; charset=utf-8", headers=html_headers
            )

        # =============================== 非HTML ===============================
        ce = (r.headers.get("Content-Encoding") or "").strip().lower()
        excluded_headers = {
            "transfer-encoding",
            "connection",
            "content-security-policy",
            "strict-transport-security",
            "set-cookie",
        }

        body_buf = None
        residual_ce = ""
        if stream_mode:
            if ce not in ("", "identity"):
                excluded_headers |= {"content-encoding", "content-length"}
        else:
            body_buf, residual_ce = materialize_body(r, False)
            if not residual_ce:
                excluded_headers |= {"content-encoding", "content-length"}

        response_headers = [
            (k, v) for k, v in r.headers.items() if k.lower() not in excluded_headers
        ]
        response_headers.extend(response_set_cookie_headers(r))
        response_headers = fixup_response_headers(response_headers, effective_url)

        if residual_ce:
            response_headers = [
                (k, v) for k, v in response_headers if k.lower() != "content-length"
            ]
            cl = r.headers.get("Content-Length")
            if cl:
                response_headers.append(("Content-Length", cl))

        if r.status_code == 304:
            response_headers = [
                (k, v) for k, v in response_headers if k.lower() != "content-length"
            ]

        if not any(h[0].lower() == "content-type" for h in response_headers):
            guessed = mimetypes.guess_type(clean_url_for_mime(target_url))[0]
            if guessed:
                response_headers.append(("Content-Type", guessed))

        if r.status_code == 206:
            cr = r.headers.get("Content-Range", "")
            match = re.match(r"bytes\s+(\d+)-(\d+)/", cr, re.IGNORECASE)
            if match and not ce:
                length = int(match.group(2)) - int(match.group(1)) + 1
                response_headers = [
                    (k, v) for k, v in response_headers if k.lower() != "content-length"
                ]
                response_headers.append(("Content-Length", str(length)))
            if cr.lower().startswith("bytes ") and not any(
                k.lower() == "accept-ranges" for k, _ in response_headers
            ):
                response_headers.append(("Accept-Ranges", "bytes"))

        r_ct = r.headers.get("Content-Type", "") or ""
        target_path = urlparse(str(r.url or target_url)).path.lower()
        is_hls = "mpegurl" in r_ct.lower() or target_path.endswith(".m3u8")
        is_css = "text/css" in r_ct or target_path.endswith(".css")

        if not is_hls and not is_css:
            response_headers = apply_cache_headers(
                response_headers, r_ct, r.status_code, force_images=is_image
            )

        if is_hls and r.status_code == 200:
            if body_buf is None:
                body_buf, _ = materialize_body(r, stream_mode)
            manifest = body_buf.decode("utf-8-sig", errors="replace")
            manifest = rewrite_hls_manifest(manifest, str(r.url or target_url))
            manifest_headers = [
                (k, v)
                for k, v in response_headers
                if k.lower()
                not in {"content-length", "content-encoding", "content-range"}
            ]
            manifest_headers.append(
                ("Content-Type", "application/vnd.apple.mpegurl; charset=utf-8")
            )
            return Response(manifest, status=r.status_code, headers=manifest_headers)

        if is_css:
            if r.status_code == 304:
                return Response(b"", status=304, headers=response_headers)
            if body_buf is None:
                body_buf, _ = materialize_body(r, stream_mode)
            enc = guess_charset_from_bytes(body_buf, r.headers)
            try:
                css_text = body_buf.decode(enc, errors="replace")
            except LookupError:
                css_text = body_buf.decode("utf-8", errors="replace")
            css_text = rewrite_css_urls(css_text, str(r.url or target_url))
            resp_headers_css = [
                (k, v)
                for k, v in response_headers
                if k.lower() not in {"content-length", "content-encoding"}
            ]
            resp_headers_css.append(("Content-Type", "text/css; charset=utf-8"))
            resp_headers_css = apply_cache_headers(
                resp_headers_css, "text/css", r.status_code
            )
            return Response(css_text, status=r.status_code, headers=resp_headers_css)

        cacheable_media = (
            cache_key is not None
            and r.status_code == 200
            and (r_ct.startswith("image/") or "font" in r_ct.lower())
            and not residual_ce
        )
        if cacheable_media:
            if body_buf is None:
                body_buf, _ = materialize_body(r, stream_mode)
            media_cache_put(cache_key, response_headers, body_buf)
            return Response(
                body_buf,
                status=r.status_code,
                headers=response_headers,
                direct_passthrough=True,
            )

        if stream_mode:
            return Response(
                iter_body(r),
                status=r.status_code,
                headers=response_headers,
                direct_passthrough=True,
            )

        return Response(
            body_buf if body_buf is not None else b"",
            status=r.status_code,
            headers=response_headers,
            direct_passthrough=True,
        )

    except Exception as error:
        if _is_conn_error(error):
            log.warning(
                "upstream unreachable: %s (%s)",
                safe_target_url,
                type(error).__name__,
            )
            return Response(
                f"Upstream timed out: {type(error).__name__}",
                status=504,
                content_type="text/plain; charset=utf-8",
                headers=[("Cache-Control", "no-store"), ("Retry-After", "2")],
            )
        log.exception("proxy failed: %s", safe_target_url)
        return Response(
            f"Proxy request failed: {type(error).__name__}",
            status=502,
            content_type="text/plain; charset=utf-8",
        )


# ============================================================================
# 再生エンジン — maccms 系サイトの配信解決（取得・検証・キャッシュ）
# ============================================================================

# 統合プレイヤーが参照する対象サイトのメインURL。既定値は従来通り。
# 環境変数 SUB_BASE_URL で起動時に差し替えできる。対象サイトが
# ドメインを移転してもコードを触らずに追随するための口。
ENG_BASE = (
    os.environ.get("SUB_BASE_URL", "").strip().rstrip("/") or "https://loli63.top"
)
_ENG_HOST = urllib.parse.urlsplit(ENG_BASE).hostname or "loli63.top"
ENG_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)
ENG_VOD_T = ENG_BASE + "/index.php/vod/play/id/{id}/sid/{sid}/nid/{nid}.html"

ENG_EXTRA_HOSTS = {"video.lldvideo1.top", "tsbfask.com"}
ENG_SID_MAX = 20
ENG_SITE_HOSTS = lambda h: h == _ENG_HOST or h.endswith("." + _ENG_HOST)


def set_eng_base(new_base):
    """Change the unified player's target-site base URL at runtime.

    Returns the normalized base URL. Raises ValueError for anything
    that is not an http(s) URL with a host. Old-domain segment/media
    caches are dropped so a stale domain cannot serve old content.
    The change is runtime-only; a restart reverts to SUB_BASE_URL.
    """
    global ENG_BASE, _ENG_HOST, ENG_VOD_T, _media_cache_size, _eng_seg_bytes
    parsed = urllib.parse.urlsplit((new_base or "").strip())
    if parsed.scheme not in ("http", "https") or not parsed.hostname:
        raise ValueError("http(s) URL with a host is required")
    base = f"{parsed.scheme}://{parsed.netloc}".rstrip("/")
    ENG_BASE = base
    _ENG_HOST = parsed.hostname
    ENG_VOD_T = base + "/index.php/vod/play/id/{id}/sid/{sid}/nid/{nid}.html"
    with _eng_seg_lock:
        _eng_seg_cache.clear()
        _eng_seg_bytes = 0
    with _media_cache_lock:
        _media_cache.clear()
        _media_cache_size = 0
    return base


def _auto_eng_base(url):
    """Auto-sync ENG_BASE from a /go entry URL (replaces the home-page form).

    Switches only on a strong target-site signal so browsing an ordinary
    site cannot poison the unified player's base:
      * host family match: digits stripped from the host equal those of
        the current ENG host (loli63.top -> loli61.top), or loli<digits>.top
      * or a maccms vod path (/index.php/vod/, /vod/play/, /vod/detail/,
        /voddetail/, /vodplay/) -- a deep link into the same-system site.
    Runtime-only, same as set_eng_base: a restart reverts to SUB_BASE_URL.
    """
    try:
        parsed = urllib.parse.urlsplit(url or "")
    except Exception:
        return
    if parsed.scheme not in ("http", "https") or not parsed.hostname:
        return
    host = parsed.hostname.lower()
    path = (parsed.path or "").lower()
    skeleton = re.sub(r"\d+", "", host)
    cur_skeleton = re.sub(r"\d+", "", (_ENG_HOST or "").lower())
    is_family = bool(re.fullmatch(r"loli\d+\.top", host)) or (
        bool(skeleton) and skeleton == cur_skeleton
    )
    is_vod = any(
        m in path
        for m in ("/index.php/vod/", "/vod/play/", "/vod/detail/", "/voddetail/", "/vodplay/")
    )
    if not (is_family or is_vod):
        return
    base = f"{parsed.scheme}://{parsed.netloc}".rstrip("/")
    if base == ENG_BASE:
        return
    try:
        set_eng_base(base)
        log.info("eng_base auto -> %s (from /go host=%s)", base, host)
    except ValueError:
        pass


ENG_LOW = string.ascii_lowercase
ENG_ALNUM = string.ascii_lowercase + string.digits
ENG_MINT_TTL = 86400 - 600
_eng_mlock, _eng_mint = threading.Lock(), {"v": None, "t": 0}


def _eng_ck_make():
    r = secrets.choice(ENG_LOW) + "".join(secrets.choice(ENG_ALNUM) for _ in range(7))
    return {"oneyou": r, r: str(int(time.time()) - 5)}, time.time()


def eng_ck(force=False):
    with _eng_mlock:
        if _eng_mint["v"] and not force and time.time() - _eng_mint["t"] < ENG_MINT_TTL:
            return _eng_mint["v"]
        jar, t = _eng_ck_make()
        v = "; ".join(f"{k}={x}" for k, x in jar.items())
        _eng_mint.update(v=v, t=t)
        return v


# ---- 共有コネクションプール（セグメント連続取得でハンドシェイクを繰り返さない） ----
_ENG_TIMEOUT_PAGE = urllib3.Timeout(connect=6.0, read=25.0)
_ENG_TIMEOUT_MEDIA = urllib3.Timeout(connect=6.0, read=20.0)

_eng_pool = urllib3.PoolManager(
    num_pools=64,
    maxsize=16,
    block=False,
    retries=False,
    cert_reqs="CERT_NONE",
)


class _RawResp:
    __slots__ = ("status_code", "headers", "content", "raw")

    def __init__(self, status_code, headers, content=None, raw=None):
        self.status_code = status_code
        self.headers = headers
        self.content = content
        self.raw = raw

    @property
    def text(self):
        return (self.content or b"").decode("utf-8", "replace")

    def close(self):
        if self.raw is not None:
            try:
                self.raw.close()
            except Exception:
                pass

    def stream(self, amt=65536, decode_content=True):
        return self.raw.stream(amt, decode_content=decode_content)

    def release_conn(self):
        if self.raw is None:
            return
        try:
            self.raw.release_conn()
        except Exception:
            pass


class _ImpHeaders(dict):
    """dict headers with a getlist() shim for _uni_jar_absorb."""

    def __init__(self, items, set_cookies):
        super().__init__(items)
        self._set_cookies = list(set_cookies)

    def getlist(self, name):
        if name.lower() == "set-cookie":
            return list(self._set_cookies)
        v = self.get(name)
        return [v] if v is not None else []


class _ImpResp:
    """curl_cffi response dressed as a urllib3 one for eng_fetch."""

    __slots__ = ("status", "headers", "data")

    def __init__(self, resp):
        self.status = resp.status_code
        set_cookies = []
        try:
            for ck in resp.cookies.jar:
                set_cookies.append(f"{ck.name}={ck.value}")
        except Exception:
            pass
        if not set_cookies:
            try:
                raw = resp.headers.get_list("set-cookie")
                set_cookies = list(raw or [])
            except Exception:
                pass
        self.headers = _ImpHeaders(
            {k.lower(): v for k, v in resp.headers.items()}, set_cookies
        )
        self.data = resp.content or b""

    def release_conn(self):
        pass

    def drain_conn(self):
        pass

    def close(self):
        pass


def _eng_http_imp(url, headers, timeout):
    """One GET with browser TLS impersonation (curl_cffi).

    The resolve chain normally runs on plain urllib3 with a fixed old
    UA, which Cloudflare-fronted hosts reject outright (no player cfg,
    resolve failed). This is the fallback transport for those hosts;
    UA/sec-ch-ua are aligned with the impersonated Chrome major.
    """
    h = dict(headers)
    h["User-Agent"] = REAL_CHROME_UA
    h["sec-ch-ua"] = SEC_CH_UA
    h["sec-ch-ua-mobile"] = "?0"
    h["sec-ch-ua-platform"] = '"Windows"'
    connect_t = getattr(timeout, "connect_timeout", None) or 6.0
    read_t = getattr(timeout, "read_timeout", None) or 25.0
    last = None
    for attempt in range(2):
        try:
            resp = crequests.get(
                url,
                headers=h,
                impersonate=CF_IMPERSONATE,
                timeout=(connect_t, read_t),
                allow_redirects=False,
                verify=False,
            )
            return _ImpResp(resp)
        except Exception as exc:
            last = exc
            if attempt == 0:
                time.sleep(0.15)
    raise last


def _eng_http(url, headers, *, stream=False, timeout=_ENG_TIMEOUT_MEDIA, imp=False):
    if imp and not stream:
        return _eng_http_imp(url, headers, timeout)
    last = None
    for attempt in range(2):
        try:
            return _eng_pool.request(
                "GET",
                url,
                headers=headers,
                redirect=False,
                retries=False,
                preload_content=not stream,
                decode_content=True,
                timeout=timeout,
            )
        except Exception as exc:
            last = exc
            if attempt == 0:
                time.sleep(0.15)
    raise last


def _eng_gate_hit(r):
    return r.status_code == 200 and b"sliderCaptcha_root" in r.content


def _eng_catchall(r):
    if r.status_code != 200:
        return False
    t = r.content.decode("utf-8", "ignore")
    return "<body></body>" in t and "sliderCaptcha_root" not in t and ".m3u8" not in t


def eng_fetch(url, referer, cookie, *, media=False, rng=None, stream=False, imp=False):
    h = {
        "User-Agent": ENG_UA,
        "Accept-Language": "zh-CN,zh;q=0.9,en;q=0.8",
        "Referer": referer,
        "Accept": (
            "*/*"
            if media
            else "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8"
        ),
    }
    if media:
        h["Accept-Encoding"] = "identity"
    else:
        h["Accept-Encoding"] = "gzip, deflate"
    if cookie:
        h["Cookie"] = cookie
    if rng:
        h["Range"] = rng
    timeout = _ENG_TIMEOUT_MEDIA if media else _ENG_TIMEOUT_PAGE

    r = _eng_http(url, h, stream=stream, timeout=timeout, imp=imp)
    # リダイレクトは 3 ホップまで追う（1 ホップだと中間リダイレクトで落ちる）
    for _ in range(3):
        loc = r.headers.get("location")
        if r.status not in (301, 302, 303, 307, 308) or not loc:
            break
        try:
            r.drain_conn()
        except Exception:
            pass
        url = urllib.parse.urljoin(url, loc)
        r = _eng_http(url, h, stream=stream, timeout=timeout, imp=imp)

    if r.status >= 400:
        log.info("sub upstream %s %s (ref=%s)", r.status, url, referer[:60])

    if stream:
        return _RawResp(r.status, r.headers, raw=r), False

    body = r.data
    try:
        r.release_conn()
    except Exception:
        pass
    resp = _RawResp(r.status, r.headers, content=body)
    return resp, _eng_gate_hit(resp)


def _eng_iter(r, chunk=65536):
    try:
        for piece in r.stream(chunk, decode_content=True):
            if piece:
                yield piece
    except Exception:
        pass
    finally:
        try:
            r.release_conn()
        except Exception:
            pass


def eng_b64e(x):
    return base64.urlsafe_b64encode(x.encode()).decode().rstrip("=")


def eng_b64d(x):
    return base64.urlsafe_b64decode(x + "=" * (-len(x) % 4)).decode()


def eng_arg(name):
    """base64 引数を安全に取り出す。欠落・破損は空文字。"""
    try:
        return eng_b64d(request.args.get(name, ""))
    except Exception:
        return ""


_eng_cdn, _eng_cl = {}, threading.Lock()


def _eng_host_allow(h, ttl=86400):
    if not h:
        return
    with _eng_cl:
        _eng_cdn[h] = time.time() + ttl
        if len(_eng_cdn) > 500:
            now = time.time()
            for k in [k for k, v in _eng_cdn.items() if v < now]:
                _eng_cdn.pop(k, None)


def _eng_host_allow_all(base, text):
    _eng_host_allow(urllib.parse.urlsplit(base).hostname)
    for line in text.splitlines():
        s = line.strip()
        if not s:
            continue
        if s.startswith("#"):
            tgts = [m.group(1) for m in re.finditer(r'URI="([^"]+)"', s)]
        else:
            tgts = [s]
        for t in tgts:
            _eng_host_allow(
                urllib.parse.urlsplit(urllib.parse.urljoin(base, t)).hostname
            )


def _eng_host_public(h):
    if not h or h == "localhost":
        return False
    if re.fullmatch(r"[0-9.]+", h):
        try:
            return ipaddress.ip_address(h).is_global
        except ValueError:
            return False
    return "." in h


def eng_host_ok(u):
    p = urllib.parse.urlsplit(u)
    if p.scheme not in ("http", "https"):
        return False
    h = p.hostname or ""
    if not _eng_host_public(h):
        return False
    if ENG_SITE_HOSTS(h) or any(h == e or h.endswith("." + e) for e in ENG_EXTRA_HOSTS):
        return True
    with _eng_cl:
        exp = _eng_cdn.get(h)
    return bool(exp and exp > time.time())


def eng_ttl_of(text):
    if "#EXT-X-ENDLIST" in text:
        return 86400
    if "#EXT-X-PLAYLIST-TYPE:VOD" in text:
        return 86400
    m = re.search(r"#EXT-X-TARGETDURATION:(\d+)", text)
    return max(6, (int(m.group(1)) // 2) if m else 6)


def _eng_sids(sid):
    out = []
    for s in (sid, sid + 1, sid - 1, sid + 2, sid - 2):
        if s >= 1 and s not in out:
            out.append(s)
    out += [s for s in range(1, ENG_SID_MAX + 1) if s not in out]
    return out


def _eng_player_cfg(html):
    i = html.find("player_aaaa")
    if i < 0:
        return None
    j = html.find("{", i)
    if j < 0:
        return None
    depth, k, ins, esc = 0, j, False, False
    while k < len(html):
        ch = html[k]
        if ins:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                ins = False
        elif ch == '"':
            ins = True
        elif ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                break
        k += 1
    if depth:
        return None
    try:
        o = json.loads(html[j : k + 1])
    except Exception:
        return None
    return o if isinstance(o, dict) else None


# ---- セグメントキャッシュ（シーク・リトライを即応化） ----
_eng_seg_cache, _eng_seg_lock = {}, threading.Lock()
_eng_seg_bytes = 0
_ENG_SEG_TTL = 600
_ENG_SEG_MAX_ITEM = 4 * 1024 * 1024
_ENG_SEG_MAX_BYTES = 32 * 1024 * 1024


def _eng_seg_get(k):
    now = time.time()
    with _eng_seg_lock:
        e = _eng_seg_cache.get(k)
        if not e:
            return None
        if now > e["exp"]:
            _eng_seg_cache.pop(k, None)
            return None
        return e


def _eng_seg_put(k, h, body, status):
    global _eng_seg_bytes
    if status != 200 or not body or len(body) > _ENG_SEG_MAX_ITEM:
        return
    with _eng_seg_lock:
        old = _eng_seg_cache.pop(k, None)
        if old:
            _eng_seg_bytes -= len(old["body"])
        _eng_seg_cache[k] = {"h": h, "body": body, "exp": time.time() + _ENG_SEG_TTL}
        _eng_seg_bytes += len(body)
        while _eng_seg_bytes > _ENG_SEG_MAX_BYTES and _eng_seg_cache:
            oldest = min(_eng_seg_cache, key=lambda x: _eng_seg_cache[x]["exp"])
            _eng_seg_bytes -= len(_eng_seg_cache.pop(oldest)["body"])


def _eng_seg_tee(gen, k, h, status):
    buf, total = [], 0
    for piece in gen:
        yield piece
        if total + len(piece) <= _ENG_SEG_MAX_ITEM:
            buf.append(piece)
            total += len(piece)
        else:
            buf = []
            total = _ENG_SEG_MAX_ITEM + 1
    if buf:
        _eng_seg_put(k, h, b"".join(buf), status)


# ---- セグメント/鍵 URL の抽出（先読み・配信で共用） ----


def _eng_seg_urls(ent):
    base = ent["base"]
    out = []
    for line in ent["text"].splitlines():
        s = line.strip()
        if s and not s.startswith("#"):
            out.append(urllib.parse.urljoin(base, s))
    return out


def _eng_key_url(ent):
    m = re.search(r'#EXT-X-KEY:[^\n]*URI="([^"]+)"', ent["text"])
    if m:
        return urllib.parse.urljoin(ent["base"], m.group(1))
    return ""


# ===========================================================================
# 統合プレイヤー — maccms 系サイトの配信を解決して自前プレイヤーで再生
# ===========================================================================
# 通常プロキシで再生ページ（player_aaaa / player_data を含むページ）を
# 開いたとき、埋め込み配信が死んでいたら、専用エンジンの手順（プレイヤー
# 設定の抽出 → iframe 再生エンドポイント探索 → m3u8 検証）で生きてる
# 配信を解決し直し、main 自前のプレイヤーで再生する。発動条件は
# 「再生ページのマーカーがある＋元の配信が死んでいる」場合だけ。
# それ以外のページ・サイトには一切触らない。PIN はなし。
UNI_PLAYER = os.environ.get("UNI_PLAYER", "1").strip() != "0"
UNI_BUTTON = os.environ.get("UNI_BUTTON", "1").strip() != "0"
UNI_PATTERN = os.environ.get("UNI_PATTERN", "1").strip() != "0"
# 詳細リンクのクリックで詳細ページを飛ばし、最初の再生へ直行する
UNI_DIRECT_DETAIL = os.environ.get("UNI_DIRECT_DETAIL", "0").strip() == "1"
UNI_PREFETCH_INIT = int(os.environ.get("UNI_PREFETCH_INIT", "0") or 0)
UNI_PREFETCH_AHEAD = int(os.environ.get("UNI_PREFETCH_AHEAD", "2") or 2)

_uni_pc, _uni_lock = {}, threading.Lock()
_uni_last_diag = {}
_uni_live = {}
_uni_skip = {}
_uni_pf_inflight, _uni_pf_lock = set(), threading.Lock()

_UNI_PLAY_RE = re.compile(r"/vod/play/id/(\d+)/sid/(\d+)/nid/(\d+)", re.I)
# maccms8 型: /vodplay/{id}-{src}-{ep}/ (末尾 .html / スラッシュ無しも可)
_UNI_PLAY8_RE = re.compile(r"/vodplay/(\d+)-(\d+)-(\d+)(?:\.html)?/?$", re.I)
_uni_resolving = set()


_UNI_PLAY_TAIL_RE = re.compile(
    r"/vod/play/id/\d+/sid/\d+/nid/\d+(?:\.html)?$", re.I
)
_UNI_PLAY8_TAIL_RE = re.compile(
    r"/vodplay/\d+-\d+-\d+(?:\.html)?/?$", re.I
)


def _uni_normalize_play_url(url):
    """Collapse a doubled maccms play path back to the real play URL.

    Sites that resolve relative links against <base href> can still
    produce /index.php/vod/detail/id/index.php/vod/play/... when the
    link is built by page JS (server-side rewriting never sees it, and
    the <base> tag itself is stripped). That URL 404s upstream and the
    unified player reports resolve failed. The doubled form is never
    a legitimate URL, so rewriting it is always safe.
    """
    try:
        p = urllib.parse.urlsplit(url or "")
    except Exception:
        return url
    m = _UNI_PLAY_TAIL_RE.search(p.path or "") or _UNI_PLAY8_TAIL_RE.search(
        p.path or ""
    )
    if not m:
        return url
    prefix = (p.path or "")[: m.start()]
    if "/vod/detail/" not in prefix and "/voddetail/" not in prefix:
        return url
    new_path = ("/index.php" if prefix.endswith("index.php") else "") + (
        p.path or ""
    )[m.start():]
    return urllib.parse.urlunsplit((p.scheme, p.netloc, new_path, p.query, ""))


def _uni_pattern_match(url):
    """再生ページURLなら (id, sid, nid)。

    maccms10 型 …/vod/play/id/…/sid/…/nid/… と
    maccms8 型 …/vodplay/{id}-{src}-{ep}/ の両方に対応する。
    """
    try:
        p = urllib.parse.urlsplit(url or "")
    except Exception:
        return None
    if p.scheme not in ("http", "https") or not p.hostname:
        return None
    m = _UNI_PLAY_RE.search(p.path or "") or _UNI_PLAY8_RE.search(p.path or "")
    if not m:
        return None
    return int(m.group(1)), int(m.group(2)), int(m.group(3))


def _uni_skipped(url):
    """「元のページで見る」を選んでから 600 秒以内なら自動切替を抑止する。"""
    with _uni_lock:
        ts = _uni_skip.get(url)
    return bool(ts and time.time() - ts < 600)


def _uni_resolve_bg(play_url, incoming_cookie=""):
    """画面を返した後に裏で解決を温めておく（キャッシュ＋プリフェッチ）。"""
    with _uni_lock:
        if play_url in _uni_resolving:
            return
        _uni_resolving.add(play_url)

    def run():
        try:
            _uni_resolve_fresh(play_url, incoming_cookie)
        except Exception:
            pass
        finally:
            with _uni_lock:
                _uni_resolving.discard(play_url)

    threading.Thread(target=run, daemon=True).start()


def _uni_ck_for(ref):
    """ref（解決元ページ）に対応するエントリのクッキーを返す。なければ現在のミント。"""
    with _uni_lock:
        for v in _uni_pc.values():
            if v.get("ref") == ref and v.get("ck"):
                return v["ck"]
    return eng_ck()


def _uni_jar_absorb(resp, jar):
    """レスポンスの Set-Cookie を jar に取り込む。新しく増えた名前を返す。"""
    new = []
    try:
        hdrs = getattr(resp, "headers", None)
        if hdrs is None:
            return new
        vals = []
        getlist = getattr(hdrs, "getlist", None)
        if callable(getlist):
            vals = list(getlist("Set-Cookie") or [])
        if not vals:
            v = hdrs.get("Set-Cookie") or hdrs.get("set-cookie")
            if v:
                vals = [v]
        for v in vals:
            first = str(v).split(";", 1)[0].strip()
            if "=" not in first:
                continue
            name, val = first.split("=", 1)
            name = name.strip()
            if not name:
                continue
            if name not in jar:
                new.append(name)
            jar[name] = val.strip()
    except Exception:
        pass
    return new


def _uni_cookie_with(base_cookie, jar):
    if not jar:
        return base_cookie
    extra = "; ".join(f"{k}={v}" for k, v in jar.items())
    return (base_cookie + "; " + extra) if base_cookie else extra


def _brace_json(html, marker):
    i = html.find(marker)
    if i < 0:
        return None
    j = html.find("{", i)
    if j < 0:
        return None
    depth, k, ins, esc = 0, j, False, False
    while k < len(html):
        ch = html[k]
        if ins:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                ins = False
        elif ch == '"':
            ins = True
        elif ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                break
        k += 1
    if depth:
        return None
    try:
        o = json.loads(html[j : k + 1])
    except Exception:
        return None
    return o if isinstance(o, dict) else None


def _uni_player_cfg(html):
    cfg = _eng_player_cfg(html)
    if cfg:
        return cfg
    return _brace_json(html, "player_data")


def _uni_cfg_url(cfg):
    if not isinstance(cfg, dict):
        return ""
    u = (cfg.get("url") or "").strip().replace("\\/", "/")
    if not u:
        return ""
    if str(cfg.get("encrypt") or "0") == "2":
        try:
            u = base64.b64decode(u + "=" * (-len(u) % 4)).decode("utf-8", "replace")
        except Exception:
            pass
    return u


def _uni_plausible_playlist(text):
    """#EXTM3U 前提で、実体のあるプレイリストかを見る（main-25）。

    メディア型（#EXTINF）／マスター型（#EXT-X-STREAM-INF）／
    .m3u8 参照あり／素のセグメント列挙型（# で始まらない行あり）
    のいずれなら可。タグだけの空プレイリストは不可。
    """
    if not text:
        return False
    if "#EXTINF" in text or "#EXT-X-STREAM-INF" in text or ".m3u8" in text:
        return True
    for line in text.splitlines():
        s = line.strip()
        if s and not s.startswith("#"):
            return True
    return False


def _uni_is_play_page(html_text):
    if isinstance(html_text, bytes):
        html_text = html_text.decode("utf-8", "replace")
    return "player_aaaa" in html_text or "player_data" in html_text


def _uni_stream_live(u, ref):
    now = time.time()
    with _uni_lock:
        hit = _uni_live.get(u)
        if hit and now - hit[0] < 300:
            return hit[1]
    ok = False
    try:
        rp, _ = eng_fetch(u, ref, eng_ck(), media=True)
        ok = rp.status_code == 200 and b"#EXTM3U" in (rp.content or b"")
    except Exception:
        ok = False
    with _uni_lock:
        _uni_live[u] = (now, ok)
    return ok


def _uni_rewrite_text(text, base, ref):
    rb, out = eng_b64e(ref), []
    is_master = "#EXT-X-STREAM-INF" in text

    def route(absu):
        # バリアント（プレイリスト）かセグメントかはパスではなく
        # プレイリストの構造で決める。メディア型にある
        # /index.php/m3u8/ts/<token> はセグメントの置き場。
        if is_master or urllib.parse.urlparse(absu).path.endswith(".m3u8"):
            return f"/__relay/u_pl?u={eng_b64e(absu)}&r={rb}"
        return f"/__relay/u_seg?u={eng_b64e(absu)}&r={rb}"

    for line in text.splitlines():
        s = line.strip()
        if not s:
            continue
        if s.startswith("#"):

            def _uri(m, tag=s):
                absu = urllib.parse.urljoin(base, m.group(1))
                if tag.startswith("#EXT-X-KEY"):
                    tgt = f"/__relay/u_key?u={eng_b64e(absu)}&r={rb}"
                elif tag.startswith("#EXT-X-MAP"):
                    tgt = f"/__relay/u_seg?u={eng_b64e(absu)}&r={rb}"
                else:
                    tgt = route(absu)
                return f'URI="{tgt}"'

            out.append(re.sub(r'URI="([^"]+)"', _uri, s))
        else:
            out.append(route(urllib.parse.urljoin(base, s)))
    return "\n".join(out) + "\n"


def _uni_rewrite(ent):
    return _uni_rewrite_text(ent["text"], ent["base"], ent["ref"])


def _uni_prefetch_one(ent, u):
    try:
        r, _ = eng_fetch(u, ent["ref"], ent.get("ck") or eng_ck(), media=True)
        if r.status_code == 200 and r.content:
            if u == ent.get("key_url"):
                _eng_key_put(u, r.content)
            else:
                h = [
                    ("Content-Type", r.headers.get("content-type", "video/mp2t")),
                    ("Accept-Ranges", "bytes"),
                    ("Cache-Control", "public, max-age=3600"),
                    ("content-length", str(len(r.content))),
                ]
                _eng_seg_put(u, h, r.content, 200)
    except Exception:
        pass
    finally:
        with _uni_pf_lock:
            _uni_pf_inflight.discard(u)


def _uni_prefetch(ent, start, count):
    if count <= 0:
        return
    targets = (ent.get("seg_urls") or [])[start : start + count]
    if start == 0 and ent.get("key_url"):
        targets = [ent["key_url"]] + targets
    for u in targets:
        if u != ent.get("key_url") and _eng_seg_get(u) is not None:
            continue
        with _uni_pf_lock:
            if u in _uni_pf_inflight:
                continue
            _uni_pf_inflight.add(u)
        threading.Thread(target=_uni_prefetch_one, args=(ent, u), daemon=True).start()


def _uni_resolve(play_url, incoming_cookie=""):
    with _uni_lock:
        ent = _uni_pc.get(play_url)
        if ent and time.time() < ent["exp"]:
            return ent
        busy = play_url in _uni_resolving
    if busy:
        # 裏で解決中なら便乗して待つ（二重に相手を叩かない・）
        for _ in range(60):
            time.sleep(0.5)
            with _uni_lock:
                ent = _uni_pc.get(play_url)
                if ent and time.time() < ent["exp"]:
                    return ent
                if play_url not in _uni_resolving:
                    break
    return _uni_resolve_fresh(play_url, incoming_cookie)


def _uni_resolve_fresh(play_url, incoming_cookie=""):
    with _uni_lock:
        ent = _uni_pc.get(play_url)
        if ent and time.time() < ent["exp"]:
            return ent
    # sub と同じく、ミント済みゲートクッキー付きで解決する。
    # 1回目が失敗なら理由を問わずクッキーを作り直してもう一度試す
    # （失敗理由を問わない再試行）。
    log.info("uni: resolve start: %s", play_url)
    ent, _ = _uni_resolve_once(play_url, eng_ck())
    if ent is None:
        ent, _ = _uni_resolve_once(play_url, eng_ck(force=True))
    if ent is None:
        # Third attempt for hosts the plain resolve transport cannot
        # pass (Cloudflare-fronted etc.): browser TLS impersonation
        # plus the browser's own cookies for the play host (verification
        # grants / cf_clearance live there, not in the mint jar).
        host = urllib.parse.urlsplit(play_url).hostname or ""
        jar2 = dict(cf_cookies_for(host) or {})
        jar2.update(browser_cookies_for(host, incoming_cookie))
        log.info("uni: resolve imp attempt: %s (browser ck=%s)", play_url, sorted(jar2))
        ent, _ = _uni_resolve_once(
            play_url, _uni_cookie_with(eng_ck(), jar2), imp=True
        )
    if ent is None:
        log.info("uni: resolve failed: %s", play_url)
    else:
        log.info("uni: resolve ok: %s", play_url)
    return ent


def _uni_resolve_once(play_url, cookie, imp=False):
    p = urllib.parse.urlsplit(play_url)
    if p.scheme not in ("http", "https") or not p.hostname:
        return None, False
    origin = f"{p.scheme}://{p.netloc}"
    # 再生ページ自体の取得が失敗（gate / 非200）でも、URL の形から
    # 入れる後段の探索（maccms10 の iframe 探索など）は試す。
    jar = {}
    state = {"ck": cookie}
    html, cfg = "", None
    gate_hit = False
    play_st = None
    try:
        r, g0 = eng_fetch(play_url, origin + "/", state["ck"], imp=imp)
        play_st = r.status_code
        _new = _uni_jar_absorb(r, jar)
        if _new:
            log.info("uni: jar +%s (play)", _new)
            state["ck"] = _uni_cookie_with(cookie, jar)
        if g0:
            gate_hit = True
        elif r.status_code == 200:
            html = r.text or ""
            cfg = _uni_player_cfg(html)
    except Exception:
        pass
    log.info("uni: play fetch st=%s gate=%s cfg=%s", play_st, gate_hit, bool(cfg))
    title = None
    if isinstance(cfg, dict):
        vd = cfg.get("vod_data")
        if isinstance(vd, dict):
            title = vd.get("vod_name") or vd.get("title")
        title = title or cfg.get("title")

    tried = set()

    def verify(u, ref):
        nonlocal gate_hit
        if not u or u in tried:
            return None
        tried.add(u)
        for _try in range(2):
            try:
                rp, g = eng_fetch(u, ref, state["ck"], media=True, imp=imp)
            except Exception:
                return None
            _new = _uni_jar_absorb(rp, jar)
            if _new:
                log.info("uni: jar +%s (verify)", _new)
                state["ck"] = _uni_cookie_with(cookie, jar)
            if g:
                gate_hit = True
                log.info("uni: verify gate: %s", u[:80])
                return None
            if rp.status_code != 200:
                log.info("uni: verify st=%s: %s", rp.status_code, u[:80])
                return None
            if b"#EXTM3U" not in (rp.content or b""):
                log.info("uni: verify not-m3u8: %s", u[:80])
                return None
            if _uni_plausible_playlist(rp.text):
                log.info("uni: verify ok: %s", u[:80])
                return rp.text
            if _try == 0 and _new:
                # 空プレイリスト＋新規クッキー: セッションが揃った
                # 可能性。更新後のクッキーでもう一度だけ取る。
                log.info("uni: verify retry with jar cookies: %s", u[:80])
                continue
            tags = [
                l.strip()[:40]
                for l in rp.text.splitlines()
                if l.strip().startswith("#")
            ][:5]
            log.info("uni: verify no-media tags=%s: %s", tags, u[:80])
            return None
        return None

    cand = ""
    if cfg:
        cu = _uni_cfg_url(cfg)
        if cu:
            cand = urllib.parse.urljoin(play_url, cu)
    text = verify(cand, play_url) if cand else None
    ref = play_url

    # maccms10 型: /index.php/vod/play/id/{id}/sid/{sid}/nid/{nid}.html
    # → iframe 再生エンドポイントを sid 候補で探索（sub と同じ手順）
    if text is None:
        m = re.search(r"/vod/play/id/(\d+)/sid/(\d+)/nid/(\d+)", play_url)
        if m:
            vid, sid, nid = (int(m.group(1)), int(m.group(2)), int(m.group(3)))

            def try_iframe(base_origin, ref_url):
                nonlocal gate_hit
                t0 = time.time()
                for s in _eng_sids(sid):
                    if time.time() - t0 > 20:
                        break
                    ifr = (
                        f"{base_origin}/index.php/m3u8play/play/id/{vid}"
                        f"/nid/{nid}/sid/{s}"
                    )
                    try:
                        ri, g = eng_fetch(ifr, ref_url, state["ck"], imp=imp)
                    except Exception as e:
                        log.info("uni: iframe sid=%s exc=%s", s, type(e).__name__)
                        continue
                    _new = _uni_jar_absorb(ri, jar)
                    if _new:
                        log.info("uni: jar +%s (iframe)", _new)
                        state["ck"] = _uni_cookie_with(cookie, jar)
                    ca = _eng_catchall(ri)
                    log.info(
                        "uni: iframe sid=%s st=%s gate=%s catchall=%s",
                        s,
                        ri.status_code,
                        g,
                        ca,
                    )
                    if g:
                        gate_hit = True
                        continue
                    if ri.status_code != 200 or ca:
                        continue
                    body = ri.text.replace("\\/", "/")
                    u = None
                    mm = re.search(r"cur_PlayUrl\s*=\s*['\"]([^'\"]+)['\"]", body)
                    if mm:
                        u = urllib.parse.urljoin(base_origin, mm.group(1))
                    else:
                        mm = re.search(
                            r"https?://[^\s\"'()<>\\]+\.m3u8[^\s\"'()<>\\]*", body
                        )
                        u = mm.group(0) if mm else None
                    t = verify(u, ifr)
                    if t is not None:
                        return t, u, ifr
                return None

            hit = try_iframe(origin, play_url)
            if hit is None:
                # 入力URLのドメインが古い場合に備え、設定済みメインURL
                # （ENG_BASE）側でも同じ id で試す。
                base_origin = (ENG_BASE or "").rstrip("/")
                if base_origin and base_origin != origin:
                    alt_play = ENG_VOD_T.format(id=vid, sid=sid, nid=nid)
                    log.info("uni: pattern fallback to ENG_BASE: %s", alt_play)
                    hit = try_iframe(base_origin, alt_play)
            if hit is not None:
                text, cand, ref = hit

    # maccms8 型: /vodplay/{id}-{src}-{ep}/ → 別 src の再生ページを試す。
    # 入力URLのドメインが古い場合に備え、同一オリジンで駄目なら
    # 設定済みメインURL (ENG_BASE) 側でも同じ id/ep で試す
    # (maccms10 の iframe 探索と同じ ENG_BASE フォールバック)。
    if text is None:
        m = _UNI_PLAY8_RE.search(p.path or "")
        if m:
            vid, src, ep = int(m.group(1)), int(m.group(2)), int(m.group(3))

            def try_vodplay(base_origin, srcs):
                nonlocal gate_hit, title
                t0 = time.time()
                for s in srcs:
                    if time.time() - t0 > 20:
                        break
                    alt = f"{base_origin}/vodplay/{vid}-{s}-{ep}/"
                    if alt == play_url:
                        continue
                    try:
                        ra, g = eng_fetch(
                            alt, base_origin + "/", state["ck"], imp=imp
                        )
                    except Exception:
                        continue
                    _new = _uni_jar_absorb(ra, jar)
                    if _new:
                        log.info("uni: jar +%s (alt)", _new)
                        state["ck"] = _uni_cookie_with(cookie, jar)
                    if g:
                        gate_hit = True
                        continue
                    if ra.status_code != 200:
                        continue
                    cfg2 = _uni_player_cfg(ra.text)
                    if not title and isinstance(cfg2, dict):
                        vd2 = cfg2.get("vod_data")
                        if isinstance(vd2, dict):
                            title = vd2.get("vod_name") or vd2.get("title")
                        title = title or cfg2.get("title")
                    cu2 = _uni_cfg_url(cfg2)
                    if not cu2:
                        continue
                    u2 = urllib.parse.urljoin(alt, cu2)
                    t = verify(u2, alt)
                    if t is not None:
                        return t, u2, alt
                return None

            hit = try_vodplay(origin, [s for s in (1, 2, 3, 4) if s != src])
            if hit is None:
                base_origin = (ENG_BASE or "").rstrip("/")
                if base_origin and base_origin != origin:
                    log.info(
                        "uni: vodplay fallback to ENG_BASE: %s/vodplay/%s-%s-%s/",
                        base_origin,
                        vid,
                        src,
                        ep,
                    )
                    hit = try_vodplay(
                        base_origin,
                        list(dict.fromkeys([src, 1, 2, 3, 4])),
                    )
            if hit is not None:
                text, cand, ref = hit

    _uni_last_diag[play_url] = (
        f"play_st={play_st} cfg={bool(cfg)} gate={gate_hit} imp={imp}"
    )
    if text is None or not cand:
        log.info("uni: attempt end: not found (gate=%s)", gate_hit)
        return None, gate_hit
    _eng_host_allow_all(cand, text)
    ent = {
        "text": text,
        "ref": ref,
        "base": cand.rsplit("/", 1)[0] + "/",
        "title": title,
        "play_url": play_url,
        "ck": state["ck"],
        "exp": time.time() + eng_ttl_of(text),
    }
    ent["body"] = _uni_rewrite(ent)
    # マスタープレイリストの行はセグメントではないので先読み対象にしない
    ent["seg_urls"] = [] if "#EXT-X-STREAM-INF" in text else _eng_seg_urls(ent)
    ent["key_url"] = _eng_key_url(ent)
    with _uni_lock:
        _uni_pc[play_url] = ent
    _uni_prefetch(ent, 0, UNI_PREFETCH_INIT)
    log.info("uni: attempt end: found (gate=%s)", gate_hit)
    return ent, gate_hit


def _uni_player_html(play_url, ent):
    import html as html_lib

    title = html_lib.escape(ent.get("title") or "統合プレイヤー")
    src = "/__relay/u_m3u8?u=" + urllib.parse.quote(eng_b64e(play_url), safe="")
    off = "/__relay/u_off?u=" + urllib.parse.quote(eng_b64e(play_url), safe="")
    return f"""<!doctype html>
<html lang="ja">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title}</title>
<style>
body{{margin:0;background:#07090f;color:#dde3ee;font:14px/1.6 system-ui,sans-serif;
display:flex;align-items:center;justify-content:center;min-height:100vh;padding:16px;box-sizing:border-box}}
.wrap{{width:min(1040px,94vw)}}
header{{display:flex;gap:12px;align-items:center;margin-bottom:12px;flex-wrap:wrap}}
.home{{padding:6px 12px;border:1px solid #2a3446;border-radius:9px;color:#9fbded;
text-decoration:none;font-size:12px;background:#101725}}
.title{{flex:1;font-weight:700;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}}
.stage{{background:#000;border:1px solid #1b2230;border-radius:12px;overflow:hidden;aspect-ratio:16/9}}
video{{display:block;width:100%;height:100%;background:#000}}
.status{{margin-top:10px;color:#758196;font-size:12px;word-break:break-all}}
.bar{{margin-top:12px;display:flex;gap:8px}}
.bar button{{padding:8px 14px;border:1px solid #2a3446;border-radius:9px;background:#131b2a;
color:#dde3ee;font:inherit;font-size:12px;cursor:pointer}}
</style>
<div class="wrap">
  <header>
    <a class="home" href="{off}">← 元のページで見る</a>
    <div class="title">{title}</div>
  </header>
  <div class="stage">
    <video id="v" controls playsinline autoplay muted preload="auto"></video>
  </div>
  <div class="bar"><button id="reload" type="button">再読み込み</button></div>
  <div class="status" id="st">読み込み中…（配信の解決に少し時間がかかることがあります）</div>
</div>
<script src="https://cdn.jsdelivr.net/npm/hls.js@1"></script>
<script>
(function () {{
  var src = "{src}";
  var v = document.getElementById("v");
  var st = document.getElementById("st");
  var hls = null, tries = 0, started = false;
  function note(m) {{ st.textContent = m; }}
  function attach() {{
    if (v.canPlayType("application/vnd.apple.mpegurl")) {{
      v.addEventListener("loadedmetadata", function () {{ started = true; note("統合プレイヤーで再生中"); }});
      v.src = src; v.play().catch(function () {{}}); return;
    }}
    if (!window.Hls || !Hls.isSupported()) {{ note("このブラウザは HLS に未対応です"); return; }}
    if (hls) {{ try {{ hls.destroy(); }} catch (e) {{}} }}
    hls = new Hls({{
      enableWorker: true,
      startFragPrefetch: true,
      maxBufferLength: 60,
      maxMaxBufferLength: 120,
      maxBufferSize: 60 * 1000 * 1000,
      fragLoadingMaxRetry: 6,
      fragLoadingRetryDelay: 500,
      fragLoadingMaxRetryTimeout: 8000,
      manifestLoadingMaxRetry: 4,
      levelLoadingMaxRetry: 4
    }});
    hls.loadSource(src);
    hls.attachMedia(v);
    hls.on(Hls.Events.MANIFEST_PARSED, function () {{ started = true; note("統合プレイヤーで再生中"); }});
    hls.on(Hls.Events.FRAG_LOADED, function () {{ tries = 0; }});
    hls.on(Hls.Events.ERROR, function (ev, d) {{
      if (!d.fatal) return;
      tries++;
      if (tries <= 8) {{
        note("再試行中… " + tries);
        if (d.type === Hls.ErrorTypes.NETWORK_ERROR) hls.startLoad();
        else if (d.type === Hls.ErrorTypes.MEDIA_ERROR) hls.recoverMediaError();
        else attach();
      }} else {{
        note("再生できませんでした: " + d.type);
      }}
    }});
    v.play().catch(function () {{}});
  }}
  document.getElementById("reload").onclick = function () {{ tries = 0; attach(); }};
  attach();
  setTimeout(function () {{
    if (!started) note("時間がかかっています。解決できていない可能性があります。再読み込みを試してください");
  }}, 60000);
}})();
</script>
</html>
"""


def _uni_maybe_switch(html_text, page_url):
    """再生ページで元の配信が死んでいたら統合プレイヤーへ切り替える。"""
    if not UNI_PLAYER:
        return None
    if isinstance(html_text, bytes):
        html_text = html_text.decode("utf-8", "replace")
    if _uni_skipped(page_url):
        return None
    cfg = _uni_player_cfg(html_text)
    if not cfg:
        return None
    cu = _uni_cfg_url(cfg)
    cand = urllib.parse.urljoin(page_url, cu) if cu else ""
    if cand and _uni_stream_live(cand, page_url):
        return None
    # 解決はここでは行わない（重いので画面が固まる）。プレイヤー画面へ
    # 遷移だけして、解決は u_watch / u_m3u8 側でやる。
    log.info("uni: auto-switch to unified player: %s", page_url)
    return redirect(
        "/__relay/u_watch?u=" + urllib.parse.quote(eng_b64e(page_url), safe="")
    )


def _uni_add_button(soup, page_url):
    a = soup.new_tag("a")
    a["href"] = "/__relay/u_watch?u=" + eng_b64e(page_url)
    a["style"] = (
        "position:fixed;right:12px;bottom:12px;z-index:99999;"
        "background:#4f83f1;color:#fff;padding:10px 14px;border-radius:10px;"
        "font:13px system-ui,sans-serif;text-decoration:none;"
        "box-shadow:0 4px 16px rgba(0,0,0,.4)"
    )
    a.string = "▶ 統合プレイヤーで開く"
    if soup.body:
        soup.body.append(a)
    else:
        soup.append(a)


@app.route("/__relay/u_watch")
def uni_watch():
    play_url = _uni_normalize_play_url(eng_arg("u"))
    if not play_url:
        return Response("bad args", status=400)
    log.info("uni: watch open: %s", play_url)
    # 解決を待たずにプレイヤー画面を即返す（真っ黒防止・）。
    # 解決は裏で温め、最終的には u_m3u8 が必要時に行う。
    ent = None
    with _uni_lock:
        hit = _uni_pc.get(play_url)
        if hit and time.time() < hit["exp"]:
            ent = hit
    if ent is None:
        _uni_resolve_bg(play_url, request.headers.get("Cookie") or "")
        ent = {"title": None}
    return Response(
        _uni_player_html(play_url, ent), content_type="text/html; charset=utf-8"
    )


_UNI_DETAIL_RE = re.compile(r"/(?:voddetail/(\d+)|vod/detail/id/(\d+))", re.I)
_uni_direct_cache = {}


def _uni_detail_id(url):
    try:
        p = urllib.parse.urlsplit(url or "")
    except Exception:
        return ""
    if p.scheme not in ("http", "https") or not p.hostname:
        return ""
    m = _UNI_DETAIL_RE.search(p.path or "")
    return (m.group(1) or m.group(2)) if m else ""


def _uni_first_play_url(html_text, detail_url):
    """詳細ページHTMLから、同じ作品IDの最初の再生リンクを取る。

    話数1・src最小を優先し、無ければ出現順の先頭。関連作品の
    再生リンク (別ID) は拾わない。
    """
    detail_id = _uni_detail_id(detail_url)
    if not detail_id:
        return ""
    cands = []
    for raw in re.findall(r"""href\s*=\s*["']([^"']+)["']""", html_text or "", re.I):
        href = raw.replace("&amp;", "&").strip()
        if not href or href.startswith(("javascript:", "#")):
            continue
        absu = urllib.parse.urljoin(detail_url, href)
        hit = _uni_pattern_match(_uni_normalize_play_url(absu))
        if hit and str(hit[0]) == detail_id:
            cands.append((hit[2], hit[1], len(cands), _uni_normalize_play_url(absu)))
    if not cands:
        return ""
    cands.sort()
    return cands[0][3]


@app.route("/__relay/u_direct")
def uni_direct():
    """詳細ページを先読みして最初の再生リンクを取り、再生へ直行する。

    詳細ページ自体は表示しない。再生リンクが取れなければ詳細ページへ
    フォールバックする (u_direct 経由の Referer は素通しなので
    ループしない)。
    """
    detail_url = eng_arg("u")
    if not detail_url or not _uni_detail_id(detail_url):
        return Response("bad args", status=400)
    play_url = ""
    with _uni_lock:
        hit = _uni_direct_cache.get(detail_url)
        if hit and time.time() < hit[1]:
            play_url = hit[0]
    if not play_url:
        try:
            origin = "{0.scheme}://{0.netloc}/".format(
                urllib.parse.urlsplit(detail_url)
            )
            resp, _gate = eng_fetch(
                detail_url,
                origin,
                request.headers.get("Cookie") or eng_ck(),
            )
            if resp.status_code == 200:
                play_url = _uni_first_play_url(resp.text, detail_url)
        except Exception as exc:
            log.info("uni: direct fetch failed: %s", type(exc).__name__)
    if not play_url:
        log.info("uni: direct fallback to detail: %s", detail_url)
        return redirect("/go?url=" + urllib.parse.quote(detail_url, safe=""))
    with _uni_lock:
        _uni_direct_cache[detail_url] = (play_url, time.time() + 600)
    log.info("uni: direct %s -> %s", detail_url, play_url)
    _uni_resolve_bg(play_url, request.headers.get("Cookie") or "")
    return redirect(
        "/__relay/u_watch?u=" + urllib.parse.quote(eng_b64e(play_url), safe="")
    )


@app.route("/__relay/u_off")
def uni_off():
    play_url = eng_arg("u")
    if play_url:
        with _uni_lock:
            _uni_skip[play_url] = time.time()
        return redirect("/go?url=" + urllib.parse.quote(play_url, safe=""))
    return redirect("/")


@app.route("/__relay/u_m3u8")
def uni_m3u8():
    play_url = _uni_normalize_play_url(eng_arg("u"))
    if not play_url:
        return Response("bad args", status=400)
    if request.args.get("retry"):
        with _uni_lock:
            _uni_pc.pop(play_url, None)
    ent = _uni_resolve(play_url, request.headers.get("Cookie") or "")
    if not ent:
        log.info("uni: m3u8 502: %s", play_url)
        diag = _uni_last_diag.get(play_url)
        body = f"resolve failed ({diag})" if diag else "resolve failed"
        return Response(body, status=502)
    live = "#EXT-X-ENDLIST" not in ent["text"]
    h = {"Cache-Control": "no-store" if live else "public, max-age=60"}
    return Response(ent["body"], 200, h, mimetype="application/vnd.apple.mpegurl")


@app.route("/__relay/u_pl")
def uni_pl():
    """バリアントプレイリストの中継（マスター配下・main-24）。"""
    u, ref = eng_arg("u"), eng_arg("r")
    if not u or not ref:
        return Response("bad args", status=400)
    if not eng_host_ok(u):
        return Response("bad host", status=400)
    try:
        r, g = eng_fetch(u, ref, _uni_ck_for(ref), media=True)
    except Exception:
        return Response("upstream", status=502)
    if r.status_code != 200 or b"#EXTM3U" not in (r.content or b""):
        body = r.content or b""
        if (
            r.status_code == 200
            and not g
            and body
            and not body.lstrip().startswith(b"<")
        ):
            # プレイリストではなく実セグメントが来た場合はそのまま返す
            log.info("uni: u_pl as-seg len=%s: %s", len(body), u[:80])
            return Response(
                body,
                200,
                {"Cache-Control": "no-store"},
                mimetype="video/mp2t",
            )
        log.info(
            "uni: u_pl ng st=%s gate=%s m3u8=%s: %s",
            r.status_code,
            g,
            b"#EXTM3U" in body,
            u[:80],
        )
        return Response("bad playlist", status=502)
    _eng_host_allow_all(u, r.text)
    base = u.rsplit("/", 1)[0] + "/"
    log.info("uni: u_pl ok: %s", u[:80])
    return Response(
        _uni_rewrite_text(r.text, base, ref),
        200,
        {"Cache-Control": "no-store"},
        mimetype="application/vnd.apple.mpegurl",
    )


@app.route("/__relay/u_key")
def uni_key():
    u, ref = eng_arg("u"), eng_arg("r")
    if not u or not ref:
        return Response("bad args", status=400)
    if not eng_host_ok(u):
        return Response("bad host", status=400)
    hit = _eng_key_get(u)
    if hit is not None:
        return Response(hit, 200, {"Content-Type": "application/octet-stream"})
    try:
        r, _ = eng_fetch(u, ref, _uni_ck_for(ref), media=True)
    except Exception:
        return Response("upstream", status=502)
    if r.status_code == 200 and r.content:
        _eng_key_put(u, r.content)
    return Response(
        r.content, r.status_code, {"Content-Type": "application/octet-stream"}
    )


@app.route("/__relay/u_seg")
def uni_seg():
    u, ref = eng_arg("u"), eng_arg("r")
    if not u or not ref:
        return Response("bad args", status=400)
    if not eng_host_ok(u):
        return Response("bad host", status=400)
    rng = request.headers.get("Range")
    ck = u if not rng else u + "|" + rng
    if not rng:
        hit = _eng_seg_get(ck)
        if hit:
            return Response(hit["body"], 200, list(hit["h"]))
    with _uni_lock:
        found = next((v for v in _uni_pc.values() if v.get("ref") == ref), None)
    if found and found.get("seg_urls") and u in found["seg_urls"]:
        _uni_prefetch(found, found["seg_urls"].index(u) + 1, UNI_PREFETCH_AHEAD)
    cookie = (found or {}).get("ck") or eng_ck()
    if not rng:
        # セグメントは丸ごと取得してから返す。ストリーム途中で切れると
        # 欠けたセグメントがプレイヤーに渡って再生が止まるため、
        # 取得失敗・短い本文はリトライで吸収する (main-55)。
        last_status = 502
        for attempt in range(3):
            try:
                r, _ = eng_fetch(u, ref, cookie, media=True)
            except Exception:
                last_status = 502
                continue
            last_status = r.status_code
            body = r.content or b""
            want = r.headers.get("content-length")
            if r.status_code == 200 and body and (
                not want or not str(want).isdigit() or len(body) >= int(want)
            ):
                h = {
                    "Content-Type": r.headers.get("content-type", "video/mp2t"),
                    "Accept-Ranges": "bytes",
                    "Cache-Control": "public, max-age=3600",
                    "content-length": str(len(body)),
                }
                _eng_seg_put(ck, list(h.items()), body, 200)
                return Response(body, 200, h)
            if r.status_code not in (403, 408, 429, 500, 502, 503, 504, 520, 521, 522, 523, 524):
                break
            if attempt < 2:
                time.sleep(0.4 * (attempt + 1))
        log.info("uni: seg failed status=%s %s", last_status, u[:80])
        return Response("upstream", status=502)
    try:
        r, _ = eng_fetch(u, ref, cookie, media=True, rng=rng, stream=True)
    except Exception:
        return Response("upstream", status=502)
    h = {
        "Content-Type": r.headers.get("content-type", "video/mp2t"),
        "Accept-Ranges": "bytes",
        "Cache-Control": "public, max-age=3600",
    }
    for k in ("content-range", "content-length"):
        if r.headers.get(k):
            h[k] = r.headers[k]
    if r.headers.get("content-encoding"):
        h.pop("content-length", None)
    gen = _eng_iter(r)
    if not rng and r.status_code == 200 and "content-length" in h:
        gen = _eng_seg_tee(gen, ck, list(h.items()), r.status_code)
    return Response(gen, r.status_code, h, direct_passthrough=True)


_eng_kc, _eng_klock = {}, threading.Lock()


def _eng_key_get(u):
    with _eng_klock:
        e = _eng_kc.get(u)
        if e and e[0] > time.time():
            return e[1]
    return None


def _eng_key_put(u, body):
    with _eng_klock:
        _eng_kc[u] = (time.time() + 300, body)
        if len(_eng_kc) > 256:
            now = time.time()
            for k in [k for k, v in _eng_kc.items() if v[0] < now]:
                _eng_kc.pop(k, None)


# ---------- 暗証番号ゲート ----------


# ---------- routes ----------


application = app.wsgi_app


def _force_http11():
    """開発サーバの keep-alive を有効化する。

    werkzeug の版によって公開クラス名が違う（WSGIServer が無い版がある）ため
    候補を総当たりする。見つからなくても BaseWSGIServer 既定で HTTP/1.1 なので
    実害はない。
    """
    try:
        from werkzeug import serving as _serving
    except Exception:
        return False
    for name in ("WSGIServer", "ThreadedWSGIServer", "BaseWSGIServer"):
        cls = getattr(_serving, name, None)
        if cls is None:
            continue
        try:
            cls.protocol_version = "HTTP/1.1"
            return True
        except Exception:
            continue
    return False


if __name__ == "__main__":
    # セグメント連続取得でクライアント接続を張り直さないよう HTTP/1.1 を強制
    _force_http11()
    port = int(os.environ.get("PORT", "5000"))
    print_startup_banner(port)
    run_simple("0.0.0.0", port, application, threaded=True, use_reloader=False)
