from aac.encoder.twoloop.build import LIBRARY, ROOTS, library
from . import Package

package = Package("aac-encoder-twoloop", "aac/encoder/twoloop/ffmpeg.patch", "libavcodec/aaccoder",
                  ROOTS, library, ("--enable-encoder=aac",), co_compiled=(("libavcodec/aaccoder", LIBRARY),))
