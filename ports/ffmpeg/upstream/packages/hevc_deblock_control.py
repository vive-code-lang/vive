from h26x.hevc_deblock_control.build import FLAGS, ROOTS, library
from . import Package


package = Package("hevc-deblock-control", "h26x/hevc_deblock_control/ffmpeg.patch",
                  "libavcodec/hevc/filter", tuple(ROOTS.values()), library, FLAGS)
