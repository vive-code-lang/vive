from avfilter.showvolume.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="showvolume",
    patch="avfilter/showvolume/ffmpeg.patch",
    caller="libavfilter/avf_showvolume",
    roots=ROOTS,
    library=library,
    native_options=(FILTERS,),
)
