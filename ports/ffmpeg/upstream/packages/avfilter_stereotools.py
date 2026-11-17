from avfilter.stereotools.build import FILTER, ROOTS, library
from . import Package

package = Package(
    feature="stereotools", patch="avfilter/stereotools/ffmpeg.patch",
    caller="libavfilter/af_stereotools",
    roots=("stereo_frame", *(name for names in ROOTS.values() for name in names)),
    library=library, native_options=(FILTER,),
)
