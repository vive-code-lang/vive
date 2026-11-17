from avformat.format_nal.build import FLAGS, ROOTS, library
from . import Package

package = Package("format-nal", "avformat/format_nal/ffmpeg.patch", "libavformat/nal", ROOTS, library, FLAGS)
