from avformat.adaptive.hls_append.build import ROOTS, library
from . import Package

package = Package("hls-append", "avformat/adaptive/hls_append/ffmpeg.patch",
                  "libavformat/hlsenc", ROOTS, library, ("--enable-muxer=hls",))
