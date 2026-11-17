from avfilter.sofalizer.build import FILTER, ROOTS, library
from . import Package

package = Package(
    feature="sofalizer", patch="avfilter/sofalizer/ffmpeg.patch",
    caller="libavfilter/af_sofalizer",
    roots=tuple(name for group in ROOTS.values() for name in group if name != "sofalizer_above"),
    library=library, native_options=(FILTER,),
    caller_conditions=(("libavfilter/af_sofalizer", "CONFIG_SOFALIZER_FILTER"),),
)
