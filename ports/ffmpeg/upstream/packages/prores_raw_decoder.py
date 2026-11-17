from prores.raw_decoder.build import ROOTS, library
from . import Package

package = Package("prores-raw-decoder", "prores/raw_decoder/ffmpeg.patch", "libavcodec/prores_raw",
                  ROOTS, library, ("--enable-decoder=prores_raw",),
                  native_patches=("native-geometry.patch",))
