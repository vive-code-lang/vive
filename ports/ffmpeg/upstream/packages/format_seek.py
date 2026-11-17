from avformat.seek.build import ROOTS, library
from . import Package


package = Package("format-seek", "avformat/seek/ffmpeg.patch", "libavformat/seek", ROOTS, library)
