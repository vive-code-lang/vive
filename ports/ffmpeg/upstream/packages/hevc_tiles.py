from h26x.hevc_tiles.build import FLAGS, ROOTS, library
from . import Package


package = Package("hevc-tiles", "h26x/hevc_tiles/ffmpeg.patch", "libavcodec/hevc/ps",
                  ROOTS, library, FLAGS)
