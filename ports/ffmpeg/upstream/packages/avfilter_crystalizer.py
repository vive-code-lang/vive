from avfilter.crystalizer.build import ROOTS, library
from . import Package

package = Package(
    feature="crystalizer", patch="avfilter/crystalizer/ffmpeg.patch",
    caller="libavfilter/af_crystalizer",
    roots=tuple(name for names in ROOTS.values() for name in names),
    library=library, native_options=("--enable-filter=crystalizer",),
)
