from h26x.vvc_ctu_driver.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-ctu-driver", "h26x/vvc_ctu_driver/ffmpeg.patch", "libavcodec/vvc/ctu", ROOTS, library, FLAGS)
