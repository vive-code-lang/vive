from h26x.vvc_mv_merge.build import FLAGS, MERGE, PREDICT, library
from . import Package


package = Package("vvc-mv-merge", "h26x/vvc_mv_merge/ffmpeg.patch", "libavcodec/vvc/mvs",
                  (*MERGE, PREDICT[0]), library, FLAGS,
                  configured_roots=(("!CONFIG_LIBVIVE_VVC_MV_AFFINE", PREDICT[1]),))
