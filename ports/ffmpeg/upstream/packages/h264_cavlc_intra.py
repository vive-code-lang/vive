from h26x.avc_cavlc_intra.build import FLAGS, ROOTS, library
from . import Package

package = Package("avc-cavlc-intra", "h26x/avc_cavlc_intra/ffmpeg.patch",
                  "libavcodec/h264_cavlc", ROOTS, library, FLAGS)
