from avfilter.delay.build import FILTERS, ROOTS, library
from . import Package, roots

package = Package(feature="delay", patch="avfilter/delay/ffmpeg.patch",
                  caller="libavfilter/af_adelay", roots=roots(ROOTS),
                  library=library, native_options=(FILTERS,))
