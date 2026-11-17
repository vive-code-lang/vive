from avfilter.dialoguenhance.build import FILTER, ROOTS, library
from . import Package, roots

package = Package(feature="dialoguenhance", patch="avfilter/dialoguenhance/ffmpeg.patch",
                  caller="libavfilter/af_dialoguenhance", roots=roots(ROOTS),
                  library=library, native_options=(FILTER,))
