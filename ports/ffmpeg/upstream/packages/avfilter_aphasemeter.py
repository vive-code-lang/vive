from avfilter.aphasemeter.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="aphasemeter",
    patch="avfilter/aphasemeter/ffmpeg.patch",
    caller="libavfilter/avf_aphasemeter",
    roots=ROOTS,
    library=library,
    native_options=(FILTERS,),
)
