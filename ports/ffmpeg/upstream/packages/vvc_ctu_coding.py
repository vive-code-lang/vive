from h26x.vvc_ctu_coding.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-ctu-coding", "h26x/vvc_ctu_coding/ffmpeg.patch", "libavcodec/vvc/ctu", ROOTS, library, FLAGS)
