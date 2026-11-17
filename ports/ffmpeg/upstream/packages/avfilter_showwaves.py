from avfilter.showwaves.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="showwaves",
    patch="avfilter/showwaves/ffmpeg.patch",
    caller="libavfilter/avf_showwaves",
    roots=ROOTS,
    library=library,
    native_options=(FILTERS,),
)
