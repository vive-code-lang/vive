from h26x.vvc_ctu_intra.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-ctu-intra", "h26x/vvc_ctu_intra/ffmpeg.patch", "libavcodec/vvc/ctu", ROOTS, library, FLAGS)
