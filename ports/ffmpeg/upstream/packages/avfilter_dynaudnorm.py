from avfilter.dynaudnorm.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="dynaudnorm",
    patch="avfilter/dynaudnorm/ffmpeg.patch",
    caller="libavfilter/af_dynaudnorm",
    roots=ROOTS,
    library=library,
    native_options=(FILTERS,),
)
