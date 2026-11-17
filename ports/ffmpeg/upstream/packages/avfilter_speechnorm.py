from avfilter.speechnorm.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="speechnorm",
    patch="avfilter/speechnorm/ffmpeg.patch",
    caller="libavfilter/af_speechnorm",
    roots=ROOTS,
    library=library,
    native_options=(FILTERS,),
)
