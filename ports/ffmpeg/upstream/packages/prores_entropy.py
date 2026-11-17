from prores.entropy.build import ROOTS, library

from . import Package

package = Package("prores-coefficients", "prores/entropy/ffmpeg.patch", "libavcodec/proresdec",
                  ROOTS, library, ("--enable-decoder=prores",))
