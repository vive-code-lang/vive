from avfilter.bs2b.build import FILTER, ROOTS, library
from . import Package, roots

package = Package(feature="bs2b", patch="avfilter/bs2b/ffmpeg.patch",
                  caller="libavfilter/af_bs2b", roots=roots(ROOTS), library=library,
                  native_options=(FILTER,))
