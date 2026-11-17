from avfilter.denorm.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="denorm",
    patch="avfilter/denorm/ffmpeg.patch",
    caller="libavfilter/af_adenorm",
    roots=tuple(root for group in ROOTS.values() for root in group),
    library=library,
    native_options=(FILTERS,),
)
