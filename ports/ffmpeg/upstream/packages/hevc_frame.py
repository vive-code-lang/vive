from h26x.hevc_frame.build import FLAGS, ROOTS, library
from . import Package


package = Package("hevc-frame", "h26x/hevc_frame/ffmpeg.patch", "libavcodec/hevc/hevcdec",
                  ROOTS, library, FLAGS)
