"""Public libavutil parsing of formats, colors, clocks and query fields."""
from avutil.parseutils.build import ROOTS, library
from . import Package

package = Package("parseutils", "avutil/parseutils/ffmpeg.patch", "libavutil/parseutils",
                  ROOTS, library, ())
