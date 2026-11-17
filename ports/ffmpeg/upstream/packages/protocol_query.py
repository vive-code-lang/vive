from avformat.protocols.udp.query.build import library
from . import Package


package = Package(
    feature='url-query', patch='avformat/protocols/udp/query/ffmpeg.patch', caller='libavformat/utils',
    roots=('url_query_options',), library=library, native_options=(),
    additional_callers=(('libavformat/urldecode', ('url_percent_decode',)),),
)
