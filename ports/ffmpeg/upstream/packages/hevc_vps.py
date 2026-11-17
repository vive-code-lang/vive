from h26x.hevc_vps.build import FLAGS, ROOTS, library
from . import Package


package = Package("hevc-vps", "h26x/hevc_vps/ffmpeg.patch", "libavcodec/hevc/ps",
                  ROOTS, library, FLAGS)
