from h26x.vvc_derived_ps.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-derived-ps", "h26x/vvc_derived_ps/ffmpeg.patch", "libavcodec/vvc/ps",
                  ROOTS, library, FLAGS)
