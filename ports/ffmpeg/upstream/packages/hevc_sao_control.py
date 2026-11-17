from h26x.hevc_sao_control.build import FLAGS, ROOTS, library
from . import Package


package = Package("hevc-sao-control", "h26x/hevc_sao_control/ffmpeg.patch",
                  "libavcodec/hevc/filter", ROOTS, library, FLAGS)
