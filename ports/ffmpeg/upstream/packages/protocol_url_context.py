from avformat.protocols.url_context.build import LIBRARY, ROOTS, library
from . import Package


package = Package('url-context','avformat/protocols/url_context/ffmpeg.patch','libavformat/avio',ROOTS,library,
                  co_compiled=(("libavformat/avio", LIBRARY),))
