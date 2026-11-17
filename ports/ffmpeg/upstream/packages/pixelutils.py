"""Public block sum-of-absolute-differences function selection."""
from avutil.pixelutils.build import ROOTS, library
from . import Package

package = Package("pixelutils", "avutil/pixelutils/ffmpeg.patch", "libavutil/pixelutils", (), library,
                  configured_roots=tuple(("CONFIG_PIXELUTILS", root) for root in ROOTS))
