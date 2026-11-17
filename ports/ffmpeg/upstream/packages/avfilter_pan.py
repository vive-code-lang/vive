from avfilter.pan.build import ROOTS, library
from . import Package

package = Package(
    feature="pan",
    patch="avfilter/pan/ffmpeg.patch",
    caller="libavfilter/af_pan",
    roots=tuple(root for group in ROOTS.values() for root in group),
    library=library,
    native_options=("--enable-filter=pan",),
)
