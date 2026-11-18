from swscale.alpha.build import ROOTS, library
from . import Package

package = Package(feature="swscale-alpha", patch="swscale/alpha/ffmpeg.patch",
                  caller="libswscale/alphablend", roots=ROOTS, library=library,
                  native_options=("--enable-filter=scale",))
