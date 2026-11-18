from avfilter.dynamic_equalizer.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="dynamic_equalizer",
    patch="avfilter/dynamic_equalizer/ffmpeg.patch",
    caller="libavfilter/af_adynamicequalizer",
    roots=ROOTS,
    library=library,
    native_options=(FILTERS,),
)
