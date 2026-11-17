from h26x.vvc_ctu_transform.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-ctu-transform", "h26x/vvc_ctu_transform/ffmpeg.patch", "libavcodec/vvc/ctu", ROOTS, library, FLAGS)
