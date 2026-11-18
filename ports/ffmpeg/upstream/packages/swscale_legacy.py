from swscale.legacy.build import ROOTS, library
from . import Package

package = Package(feature="sws-legacy", patch="swscale/legacy/ffmpeg.patch",
                  caller="libswscale/swscale", roots=ROOTS, library=library,
                  native_options=("--enable-filter=scale",))
