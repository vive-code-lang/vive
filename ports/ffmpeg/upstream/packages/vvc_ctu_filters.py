from h26x.vvc_ctu_filters.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-ctu-filters", "h26x/vvc_ctu_filters/ffmpeg.patch", "libavcodec/vvc/ctu", ROOTS, library, FLAGS)
