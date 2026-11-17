from avfilter.astats.build import ROOTS, library
from . import Package

package = Package(
    feature="astats",
    patch="avfilter/astats/ffmpeg.patch",
    caller="libavfilter/af_astats",
    roots=tuple(root for group in ROOTS.values() for root in group),
    library=library,
    native_options=("--enable-filter=astats",),
)
