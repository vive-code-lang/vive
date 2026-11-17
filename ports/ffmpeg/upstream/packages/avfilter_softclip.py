from avfilter.softclip.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="softclip",
    patch="avfilter/softclip/ffmpeg.patch",
    caller="libavfilter/af_asoftclip",
    roots=ROOTS,
    library=library,
    native_options=(FILTERS,),
)
