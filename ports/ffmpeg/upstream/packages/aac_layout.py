from aac.layout.build import FLAGS, ROOTS, library
from . import Package

package = Package("aac-layout", "aac/layout/ffmpeg.patch", "libavcodec/aac/aacdec", ROOTS, library, FLAGS)
