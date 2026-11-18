from avfilter.adaptive.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="adaptive", patch="avfilter/adaptive/ffmpeg.patch", caller="libavfilter/af_anlms",
    roots=tuple(root for group in ROOTS.values() for root in group),
    library=library, native_options=(FILTERS,),
)
