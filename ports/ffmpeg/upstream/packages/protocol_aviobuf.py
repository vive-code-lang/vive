from avformat.protocols.aviobuf.build import LIBRARY, ROOTS, library
from . import Package

package = Package('aviobuf', 'avformat/protocols/aviobuf/ffmpeg.patch', 'libavformat/aviobuf', ROOTS, library,
                  co_compiled=(('libavformat/aviobuf', LIBRARY),))
