from avfilter.format_lists.build import ROOTS, library
from . import Package

package = Package("filter-format-lists", "avfilter/format_lists/ffmpeg.patch",
                  "libavfilter/formats", ROOTS, library)
