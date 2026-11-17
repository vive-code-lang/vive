from avfilter.expression_audio.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="expression-audio", patch="avfilter/expression_audio/ffmpeg.patch",
    caller="libavfilter/aeval", roots=tuple(root for group in ROOTS.values() for root in group),
    library=library, native_options=(FILTERS,),
)
