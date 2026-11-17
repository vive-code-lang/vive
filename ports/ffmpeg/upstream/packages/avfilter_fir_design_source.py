from avfilter.fir_design_source.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="fir-design-source",
    patch="avfilter/fir_design_source/ffmpeg.patch",
    caller="libavfilter/asrc_afirsrc",
    roots=ROOTS,
    library=library,
    native_options=(FILTERS,),
)
