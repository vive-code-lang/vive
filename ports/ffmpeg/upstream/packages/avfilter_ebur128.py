from avfilter.ebur128.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="ebur128",
    patch="avfilter/ebur128/ffmpeg.patch",
    caller="libavfilter/f_ebur128",
    roots=ROOTS,
    library=library,
    native_options=(FILTERS,),
)
