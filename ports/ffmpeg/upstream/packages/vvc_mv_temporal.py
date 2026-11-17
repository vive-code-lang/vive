from h26x.vvc_mv_temporal.build import FLAGS, ROOTS, library
from . import Package

package = Package("vvc-mv-temporal", "h26x/vvc_mv_temporal/ffmpeg.patch", "libavcodec/vvc/mvs",
                  ROOTS, library, FLAGS)
