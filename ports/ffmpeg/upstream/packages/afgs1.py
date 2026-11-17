from h26x.afgs1.build import FLAGS, IMAGE, SETS, library
from . import Package


package = Package("afgs1", "h26x/afgs1/ffmpeg.patch", "libavcodec/aom_film_grain",
                  (*SETS, *IMAGE), library, FLAGS)
