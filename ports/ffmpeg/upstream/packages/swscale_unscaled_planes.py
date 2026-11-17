from swscale.unscaled_planes.build import ROOTS, library
from . import Package

package = Package(feature="sws-unscaled-planes", patch="swscale/unscaled_planes/ffmpeg.patch",
                  caller="libswscale/swscale_unscaled", roots=ROOTS, library=library,
                  native_options=("--enable-filter=scale",))
