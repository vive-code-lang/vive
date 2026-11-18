from swscale.selection.build import ROOTS, library
from . import Package

package = Package(feature="sws-selection", patch="swscale/selection/ffmpeg.patch",
                  caller="libswscale/swscale_unscaled", roots=ROOTS, library=library,
                  native_options=("--enable-filter=scale",))
