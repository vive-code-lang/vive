from avfilter.fir_convolution.build import FILTER, ROOTS, library
from . import Package, roots

package = Package(feature="fir-convolution", patch="avfilter/fir_convolution/ffmpeg.patch",
                  caller="libavfilter/af_afir", roots=roots(ROOTS), library=library,
                  native_options=(FILTER,))
