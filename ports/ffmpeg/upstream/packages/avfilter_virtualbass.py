from avfilter.virtualbass.build import FILTER, ROOTS, library
from . import Package, roots

package = Package(feature="virtualbass", patch="avfilter/virtualbass/ffmpeg.patch",
                  caller="libavfilter/af_virtualbass", roots=roots(ROOTS),
                  library=library, native_options=(FILTER,))
