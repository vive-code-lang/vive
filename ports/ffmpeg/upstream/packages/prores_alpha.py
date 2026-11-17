from prores.alpha.build import ROOTS, library

from . import Package

package = Package("prores-alpha", "prores/alpha/ffmpeg.patch", "libavcodec/proresdec",
                  ROOTS, library, ("--enable-decoder=prores",))
