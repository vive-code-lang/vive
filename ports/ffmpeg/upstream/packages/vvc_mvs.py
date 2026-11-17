from h26x.vvc_mvs.build import FLAGS, ROOTS, library
from . import Package


# The checked merge worker compares its native source views directly.
package = Package("vvc-mvs", "h26x/vvc_mvs/ffmpeg.patch", "libavcodec/vvc/mvs",
                  tuple(root for root in ROOTS if root != "vvc_mv_same"), library, FLAGS,
                  configured_roots=(("!CONFIG_LIBVIVE_VVC_MV_MERGE", "vvc_mv_same"),))
