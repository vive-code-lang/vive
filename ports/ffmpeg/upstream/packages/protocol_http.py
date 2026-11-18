from avformat.protocols.http.build import AUTH_ROOTS, HTTP_ROOTS, MODULES, library
from . import Package


package = Package(
    feature='url-http', patch='avformat/protocols/http/ffmpeg.patch', caller='libavformat/http',
    roots=tuple(root for root in HTTP_ROOTS if root not in MODULES['proxy'] and root != 'url_http_accept'),
    configured_roots=(('CONFIG_HTTP_PROTOCOL', 'url_http_accept'), *(('CONFIG_HTTPPROXY_PROTOCOL', root) for root in MODULES['proxy'])),
    library=library, native_options=('--enable-network', '--enable-protocol=http,https,httpproxy'),
    additional_callers=(('libavformat/httpauth', AUTH_ROOTS),),
)
