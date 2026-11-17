from h26x.vvc_derived_sps.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-derived-sps", "h26x/vvc_derived_sps/ffmpeg.patch", "libavcodec/vvc/ps",
                  ROOTS, library, FLAGS)
