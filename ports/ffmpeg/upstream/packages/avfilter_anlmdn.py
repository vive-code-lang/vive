from avfilter.anlmdn.build import ROOTS, library
from . import Package, roots

package = Package(feature="anlmdn", patch="avfilter/anlmdn/ffmpeg.patch",
                  caller="libavfilter/af_anlmdn", roots=tuple(root for root in roots(ROOTS) if root != "anlmdn_distance"), library=library,
                  native_options=("--enable-filter=anlmdn",))
