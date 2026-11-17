from avutil.ripemd.build import ROOTS, library
from . import Package

package = Package("ripemd", "avutil/ripemd/ffmpeg.patch", "libavutil/ripemd", ROOTS, library, ())
