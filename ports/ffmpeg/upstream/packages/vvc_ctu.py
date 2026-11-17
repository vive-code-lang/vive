from h26x.vvc_ctu.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-ctu", "h26x/vvc_ctu/ffmpeg.patch", "libavcodec/vvc/ctu", ROOTS, library, FLAGS)
