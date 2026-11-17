from avfilter.ashowinfo.build import ROOTS, library
from . import Package

package = Package(
    feature="ashowinfo",
    patch="avfilter/ashowinfo/ffmpeg.patch",
    caller="libavfilter/af_ashowinfo",
    roots=ROOTS,
    library=library,
    native_options=("--enable-filter=ashowinfo",),
)
