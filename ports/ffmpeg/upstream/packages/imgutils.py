"""FFmpeg's public image geometry, allocation, transfer and pixel fill entry points."""
from avutil.imgutils.build import ROOTS, library
from . import Package

package = Package("imgutils", "avutil/imgutils/ffmpeg.patch", "libavutil/imgutils",
                  ROOTS, library, ())
