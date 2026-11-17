from h26x.vvc_sao_control.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-sao-control", "h26x/vvc_sao_control/ffmpeg.patch",
                  "libavcodec/vvc/filter", tuple(root for root in ROOTS if root != "vvc_sao_blit"), library, FLAGS,
                  configured_roots=(("!CONFIG_LIBVIVE_VVC_ALF_CONTROL", "vvc_sao_blit"),))
