from avformat.avcc.build import FLAGS, ROOTS, library
from . import Package

package = Package("avcc", "avformat/avcc/ffmpeg.patch", "libavformat/avc", ROOTS, library, FLAGS)
