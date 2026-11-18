from avfilter.recursive_ls.build import FILTERS, FRAMES, SAMPLES, library
from . import Package

package = Package(
    feature="recursive-ls", patch="avfilter/recursive_ls/ffmpeg.patch", caller="libavfilter/af_arls",
    roots=FRAMES + SAMPLES, library=library, native_options=(FILTERS,),
)
