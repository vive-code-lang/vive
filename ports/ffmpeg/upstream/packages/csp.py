"""Public libavutil color-space metadata, color transforms and transfer curves."""
from avutil.csp.build import ROOTS, library
from . import Package

package = Package("csp", "avutil/csp/ffmpeg.patch", "libavutil/csp", ROOTS, library)
