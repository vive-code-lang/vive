from aac.encoder.quant.build import ROOTS, library
from . import Package

package = Package("aac-encoder-quant", "aac/encoder/quant/ffmpeg.patch", "libavcodec/aaccoder", ("aaceq_sections",),
                  library, ("--enable-encoder=aac",))
