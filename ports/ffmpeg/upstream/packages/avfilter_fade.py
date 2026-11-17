from avfilter.fade.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="fade", patch="avfilter/fade/ffmpeg.patch", caller="libavfilter/af_afade",
    roots=tuple(name for group in ROOTS.values() for name in group),
    library=library, native_options=(FILTERS,),
)
