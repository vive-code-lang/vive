from avfilter.crossfeed.build import FILTER, ROOTS, library
from . import Package, roots

package = Package(feature="crossfeed", patch="avfilter/crossfeed/ffmpeg.patch",
                  caller="libavfilter/af_crossfeed", roots=roots(ROOTS),
                  library=library, native_options=(FILTER,))
