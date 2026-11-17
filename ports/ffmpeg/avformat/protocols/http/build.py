"""Export the checked HTTP/1.x URL protocol callbacks."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MODULES = {
    'wire': ('url_http_line', 'url_http_body', 'url_http_write', 'url_http_shutdown'),
    'stream': ('url_http_stream', 'url_http_read'),
    'seek': ('url_http_seek',),
    'text': ('url_http_error',),
    'proxy': ('url_http_proxy_open', 'url_http_proxy_format'),
    'connect': ('url_http_connect', 'url_http_cached', 'url_http_reconnect_error'),
    'route': ('url_http_route',),
    'request': ('url_http_request',),
    'header': ('url_http_headers', 'url_http_process_line', 'url_http_date', 'url_http_icy_line'),
    'server': ('url_http_reply', 'url_http_handshake', 'url_http_listen', 'url_http_accept'),
    'session': ('url_http_open', 'url_http_scheme', 'url_http_reuse', 'url_http_close', 'url_http_short_seek'),
    'cookies': ('url_http_cookie_scope', 'url_http_cookie', 'url_http_cookies', 'url_http_cookie_string'),
    'auth': ('url_http_auth_attr', 'url_http_auth_flags', 'url_http_auth_header', 'url_http_auth_response'),
}
HTTP_ROOTS = tuple(root for module, roots in MODULES.items() if module != 'auth' for root in roots)
AUTH_ROOTS = MODULES['auth']


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    groups = []
    for name, roots in MODULES.items():
        path = HERE / (name + '.vive')
        extra = ('url_http_chunk_size',) if name == 'wire' else ()
        groups.append((path, roots + extra, (path,)))
    return archive_exports(out, native, runtime, cc, 'vive_url_http.h', 'libvive_url_http.a', groups)
