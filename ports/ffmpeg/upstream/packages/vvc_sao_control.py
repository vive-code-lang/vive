from h26x.vvc_sao_control.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-sao-control", "h26x/vvc_sao_control/ffmpeg.patch",
                  "libavcodec/vvc/filter", ROOTS, library, FLAGS)
