from aac.encoder.dsp.build import ROOTS, library
from . import Package

package = Package("aac-encoder-dsp", "aac/encoder/dsp/ffmpeg.patch", "libavcodec/aacenc", ROOTS,
                  library, ("--enable-encoder=aac",))
