from avfilter.silence_remove.build import FILTER, ROOTS, library
from . import Package

package = Package(
    feature="silence-remove", patch="avfilter/silence_remove/ffmpeg.patch",
    caller="libavfilter/af_silenceremove", roots=tuple(r for group in ROOTS.values() for r in group),
    library=library, native_options=(FILTER,),
)
