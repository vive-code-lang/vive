from aac.encoder.noise.build import ROOTS, library
from . import Package

package = Package("aac-encoder-noise", "aac/encoder/noise/ffmpeg.patch", "libavcodec/aaccoder", ("aacpn_analyze",),
                  library, ("--enable-encoder=aac",))
