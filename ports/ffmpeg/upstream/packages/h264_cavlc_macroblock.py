from h26x.avc_cavlc.build import FLAGS, ROOTS, library
from . import Package


package = Package("avc-cavlc", "h26x/avc_cavlc/ffmpeg.patch", "libavcodec/h264_cavlc",
                  ROOTS, library, FLAGS)
