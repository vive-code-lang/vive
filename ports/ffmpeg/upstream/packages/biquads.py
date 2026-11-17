from avfilter.biquads.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="biquads",
    patch="avfilter/biquads/ffmpeg.patch",
    caller="libavfilter/af_biquads",
    roots=tuple(root for roots in ROOTS.values() for root in roots),
    library=library,
    native_options=(FILTERS,),
)
