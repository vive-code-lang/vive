from avfilter.headphone.build import FILTER, ROOTS, library
from . import Package, roots

package = Package(feature="headphone", patch="avfilter/headphone/ffmpeg.patch",
                  caller="libavfilter/af_headphone", roots=roots(ROOTS),
                  library=library, native_options=(FILTER,))
