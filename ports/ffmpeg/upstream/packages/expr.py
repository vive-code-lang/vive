"""Libavutil's public arithmetic expression API."""
from avutil.expr.build import ROOTS, library
from . import Package

package = Package("expr", "avutil/expr/ffmpeg.patch", "libavutil/eval",
                  ROOTS, library, ())
