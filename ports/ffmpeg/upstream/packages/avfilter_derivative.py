from avfilter.derivative.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="derivative",
    patch="avfilter/derivative/ffmpeg.patch",
    caller="libavfilter/af_aderivative",
    roots=tuple(name for names in ROOTS.values() for name in names),
    library=library,
    native_options=(FILTERS,),
)
