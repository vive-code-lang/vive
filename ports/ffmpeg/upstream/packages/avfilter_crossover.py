from avfilter.crossover.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="crossover",
    patch="avfilter/crossover/ffmpeg.patch",
    caller="libavfilter/af_acrossover",
    roots=ROOTS,
    library=library,
    native_options=(FILTERS,),
)
