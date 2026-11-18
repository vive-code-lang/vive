from swscale.range.build import ROOTS, library
from . import Package

package = Package(feature="sws-range", patch="swscale/range/ffmpeg.patch",
                  caller="libswscale/swscale", roots=ROOTS, library=library,
                  native_options=("--enable-filter=scale",))
