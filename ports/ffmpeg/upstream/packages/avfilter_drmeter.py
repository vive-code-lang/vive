from avfilter.drmeter.build import FILTER, ROOTS, library
from . import Package

package = Package(
    feature="drmeter",
    patch="avfilter/drmeter/ffmpeg.patch",
    caller="libavfilter/af_drmeter",
    roots=ROOTS,
    library=library,
    native_options=(FILTER,),
)
