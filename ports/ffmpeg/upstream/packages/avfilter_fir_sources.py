from avfilter.fir_sources.build import DELAY, DRIVER, FILTERS, library
from . import Package

package = Package(
    feature="fir-sources", patch="avfilter/fir_sources/ffmpeg.patch",
    caller="libavfilter/asrc_afdelaysrc", roots=DRIVER + DELAY,
    library=library, native_options=(FILTERS,),
)
