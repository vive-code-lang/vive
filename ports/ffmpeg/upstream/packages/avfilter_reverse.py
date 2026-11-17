from avfilter.reverse.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="reverse",
    patch="avfilter/reverse/ffmpeg.patch",
    caller="libavfilter/f_reverse",
    roots=tuple(root for group in ROOTS.values() for root in group),
    native_options=(FILTERS,),
    library=library,
)
