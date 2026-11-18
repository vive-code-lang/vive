from avfilter.iir.build import FILTER, FIXES, ROOTS, library
from . import Package, roots

package = Package(feature="iir", patch="avfilter/iir/ffmpeg.patch",
                  caller="libavfilter/af_aiir", roots=roots(ROOTS), library=library,
                  native_options=(FILTER,), native_patches=FIXES)
