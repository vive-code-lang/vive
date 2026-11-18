from avfilter.avectorscope.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="avectorscope",
    patch="avfilter/avectorscope/ffmpeg.patch",
    caller="libavfilter/avf_avectorscope",
    roots=ROOTS,
    library=library,
    native_options=(FILTERS,),
)
