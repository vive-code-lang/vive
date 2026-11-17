from avfilter.loudnorm.build import FILTERS, ROOTS, library
from . import Package, roots

package = Package(
    feature="loudnorm",
    patch="avfilter/loudnorm/ffmpeg.patch",
    caller="libavfilter/af_loudnorm",
    roots=roots(ROOTS),
    library=library,
    native_options=(FILTERS,),
)
