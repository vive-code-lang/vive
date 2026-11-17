from h26x.vvc_mv_store.build import FLAGS, ROOTS, library
from . import Package

package = Package("vvc-mv-store", "h26x/vvc_mv_store/ffmpeg.patch", "libavcodec/vvc/mvs",
                  ROOTS, library, FLAGS)
