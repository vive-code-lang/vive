from avutil.bessel.build import library
from . import Package

package = Package("bessel", "avutil/bessel/ffmpeg.patch", "libavutil/mathematics",
                  ("bessel_i0",), library, ())
