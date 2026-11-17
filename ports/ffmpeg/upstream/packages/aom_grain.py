from h26x.aom_grain.build import FLAGS, ROOTS, library
from . import Package

package = Package("aom-grain", "h26x/aom_grain/ffmpeg.patch", "libavcodec/aom_film_grain",
                  ROOTS, library, FLAGS)
