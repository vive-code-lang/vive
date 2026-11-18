from aac.encoder.quantizers.build import ROOTS, library
from . import Package

package = Package("aac-encoder-quantizers", "aac/encoder/quantizers/ffmpeg.patch", "libavcodec/aaccoder", ("aacqf_fast", "aacqf_special"),
                  library, ("--enable-encoder=aac",))
