from h26x.vvc_derived_aps.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-derived-aps", "h26x/vvc_derived_aps/ffmpeg.patch", "libavcodec/vvc/ps",
                  ROOTS, library, FLAGS)
