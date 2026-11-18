from h26x.hevc_sps.build import FLAGS, ROOTS, library
from . import Package


package = Package("hevc-sps", "h26x/hevc_sps/ffmpeg.patch", "libavcodec/hevc/ps",
                  ROOTS, library, FLAGS)
