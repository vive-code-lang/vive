from avfilter.fir_eq_source.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="fir-eq-source",
    patch="avfilter/fir_eq_source/ffmpeg.patch",
    caller="libavfilter/asrc_afirsrc",
    roots=ROOTS,
    library=library,
    native_options=(FILTERS,),
)
