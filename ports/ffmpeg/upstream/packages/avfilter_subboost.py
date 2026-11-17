from avfilter.subboost.build import FILTER, ROOTS, library
from . import Package

package = Package(
    feature="subboost", patch="avfilter/subboost/ffmpeg.patch",
    caller="libavfilter/af_asubboost", roots=tuple(name for names in ROOTS.values() for name in names),
    library=library, native_options=(FILTER,),
)
