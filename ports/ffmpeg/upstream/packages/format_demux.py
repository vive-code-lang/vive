from avformat.demux.build import ROOTS, library
from . import Package


package = Package("format-demux", "avformat/demux/ffmpeg.patch", "libavformat/demux", ROOTS, library)
