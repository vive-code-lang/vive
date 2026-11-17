from avfilter.aresample.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="aresample",
    patch="avfilter/aresample/ffmpeg.patch",
    caller="libavfilter/af_aresample",
    roots=ROOTS,
    library=library,
    native_options=(FILTERS,),
)
