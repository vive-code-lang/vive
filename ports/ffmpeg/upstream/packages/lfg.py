"""Public libavutil lagged Fibonacci and Gaussian random generators."""
from avutil.lfg.build import ROOTS, library
from . import Package

package = Package("lfg", "avutil/lfg/ffmpeg.patch", "libavutil/lfg", ROOTS, library)
