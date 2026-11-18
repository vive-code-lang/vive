from h26x.hevc_mvs.build import FLAGS, ROOTS, library
from . import Package

package = Package("hevc-mvs", "h26x/hevc_mvs/ffmpeg.patch", "libavcodec/hevc/mvs",
                  ROOTS, library, FLAGS)
