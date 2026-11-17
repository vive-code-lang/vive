from avfilter.fft_expression.build import FILTER, ROOTS, library
from . import Package

package = Package(
    feature="fft-expression", patch="avfilter/fft_expression/ffmpeg.patch",
    caller="libavfilter/af_afftfilt", roots=tuple(name for names in ROOTS.values() for name in names),
    library=library, native_options=(FILTER,),
)
