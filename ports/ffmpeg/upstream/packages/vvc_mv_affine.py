from h26x.vvc_mv_affine.build import FLAGS, library
from . import Package


package = Package("vvc-mv-affine", "h26x/vvc_mv_affine/ffmpeg.patch", "libavcodec/vvc/mvs",
                  ("vvc_affine_corner", "vvc_affine_subblock", "vvc_affine_mvp"), library, FLAGS,
                  configured_roots=(("CONFIG_LIBVIVE_VVC_MV_MERGE", "vvc_affine_from_neighbour"),))
