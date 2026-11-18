from aac.encoder.spectral.build import ROOTS, library
from . import Package

package = Package("aac-encoder-spectral", "aac/encoder/spectral/ffmpeg.patch", "libavcodec/aaccoder", ROOTS,
                  library, ("--enable-encoder=aac",))
