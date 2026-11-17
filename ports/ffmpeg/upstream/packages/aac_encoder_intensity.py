from aac.encoder.intensity.build import ROOTS, library
from . import Package

package = Package("aac-encoder-intensity", "aac/encoder/intensity/ffmpeg.patch", "libavcodec/aacenc_is", ("aacei_search", "aacei_energy", "aacei_error", "aacei_mix"),
                  library, ("--enable-encoder=aac",))
