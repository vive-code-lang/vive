from avfilter.earwax.build import FILTER, ROOTS, library
from . import Package, roots

package = Package(feature="earwax", patch="avfilter/earwax/ffmpeg.patch",
                  caller="libavfilter/af_earwax", roots=roots(ROOTS),
                  library=library, native_options=(FILTER,))
