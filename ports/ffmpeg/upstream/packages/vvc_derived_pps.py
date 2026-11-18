from h26x.vvc_derived_pps.build import FLAGS, GEOMETRY, LIFETIME, library
from . import Package


package = Package("vvc-derived-pps", "h26x/vvc_derived_pps/ffmpeg.patch", "libavcodec/vvc/ps",
                  (*GEOMETRY, *LIFETIME), library, FLAGS)
