from avutil.murmur3.build import ROOTS, library
from . import Package

package = Package("murmur3", "avutil/murmur3/ffmpeg.patch", "libavutil/murmur3", ROOTS, library, ())
