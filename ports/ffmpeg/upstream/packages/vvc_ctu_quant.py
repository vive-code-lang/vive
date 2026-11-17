from h26x.vvc_ctu_quant.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-ctu-quant", "h26x/vvc_ctu_quant/ffmpeg.patch", "libavcodec/vvc/ctu", ROOTS, library, FLAGS)
