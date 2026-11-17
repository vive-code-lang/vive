from aac.encoder.lifecycle.build import ROOTS, library
from . import Package

package = Package("aac-encoder-lifecycle", "aac/encoder/lifecycle/ffmpeg.patch", "libavcodec/aacenc", ROOTS,
                  library, ("--enable-encoder=aac",))
