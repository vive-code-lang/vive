from avformat.demux_utils.build import ROOTS, library
from . import Package


package = Package("demux-utils", "avformat/demux_utils/ffmpeg.patch", "libavformat/demux_utils",
                  ROOTS, library)
