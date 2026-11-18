from h26x.vvc_ctu_inter.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-ctu-inter", "h26x/vvc_ctu_inter/ffmpeg.patch", "libavcodec/vvc/ctu", ROOTS, library, FLAGS)
