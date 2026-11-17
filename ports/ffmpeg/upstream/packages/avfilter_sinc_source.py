from avfilter.sinc_source.build import FILTER, ROOTS, library
from . import Package, roots

package = Package(feature="sinc-source", patch="avfilter/sinc_source/ffmpeg.patch",
                  caller="libavfilter/asrc_sinc", roots=roots(ROOTS),
                  library=library, native_options=(FILTER,))
