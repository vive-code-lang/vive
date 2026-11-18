from avfilter.correlation.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="correlation", patch="avfilter/correlation/ffmpeg.patch",
    caller="libavfilter/af_axcorrelate",
    roots=tuple(root for roots in ROOTS.values() for root in roots),
    library=library, native_options=(FILTERS,),
)
