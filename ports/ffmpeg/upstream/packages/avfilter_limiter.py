from avfilter.limiter.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="limiter",
    patch="avfilter/limiter/ffmpeg.patch",
    caller="libavfilter/af_alimiter",
    roots=tuple(root for group in ROOTS.values() for root in group),
    library=library,
    native_options=(FILTERS,),
)
