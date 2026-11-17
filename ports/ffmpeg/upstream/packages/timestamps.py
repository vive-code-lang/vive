from avutil.time.build import ROOTS, library
from . import Package

package = Package("timestamps", "avutil/time/ffmpeg.patch", "libavutil/mathematics",
                  (*ROOTS, "av_gcd"), library, ())
