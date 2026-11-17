from avfilter.parametric_eq.build import FILTER, ROOTS, library
from . import Package, roots

package = Package(feature="parametric-eq", patch="avfilter/parametric_eq/ffmpeg.patch",
                  caller="libavfilter/af_anequalizer", roots=roots(ROOTS),
                  library=library, native_options=(FILTER,), native_patches=("response-format.patch",))
