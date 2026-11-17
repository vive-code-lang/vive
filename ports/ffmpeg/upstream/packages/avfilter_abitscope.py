from avfilter.abitscope.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="abitscope",
    patch="avfilter/abitscope/ffmpeg.patch",
    caller="libavfilter/avf_abitscope",
    roots=ROOTS,
    library=library,
    native_options=(FILTERS,),
)
