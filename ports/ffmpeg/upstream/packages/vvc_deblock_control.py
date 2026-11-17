from h26x.vvc_deblock_control.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-deblock-control", "h26x/vvc_deblock_control/ffmpeg.patch",
                  "libavcodec/vvc/filter", ROOTS, library, FLAGS)
