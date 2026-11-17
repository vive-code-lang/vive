from h26x.hevc_vps_extension.build import FLAGS, ROOTS, library
from . import Package


package = Package("hevc-vps-extension", "h26x/hevc_vps_extension/ffmpeg.patch", "libavcodec/hevc/ps",
                  ROOTS, library, FLAGS)
