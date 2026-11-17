from h26x.h261_filter.build import FLAGS, ROOTS, library
from . import Package

package = Package("h261-filter", "h26x/h261_filter/ffmpeg.patch", "libavcodec/h261",
                  ROOTS, library, FLAGS)
