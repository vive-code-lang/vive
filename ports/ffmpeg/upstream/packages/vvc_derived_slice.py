from h26x.vvc_derived_slice.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-derived-slice", "h26x/vvc_derived_slice/ffmpeg.patch", "libavcodec/vvc/ps",
                  ROOTS, library, FLAGS)
