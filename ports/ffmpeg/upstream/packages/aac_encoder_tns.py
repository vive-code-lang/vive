from aac.encoder.tns.build import ROOTS, library
from . import Package

package = Package("aac-encoder-tns", "aac/encoder/tns/ffmpeg.patch", "libavcodec/aacenc_tns", ROOTS,
                  library, ("--enable-encoder=aac",))
