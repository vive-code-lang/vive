from avfilter.replaygain.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="replaygain",
    patch="avfilter/replaygain/ffmpeg.patch",
    caller="libavfilter/af_replaygain",
    roots=ROOTS,
    library=library,
    native_options=(FILTERS,),
)
