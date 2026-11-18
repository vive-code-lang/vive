from swscale.planar_copy.build import ROOTS, library
from . import Package

package = Package(feature="sws-planar-copy", patch="swscale/planar_copy/ffmpeg.patch",
                  caller="libswscale/swscale_unscaled", roots=ROOTS, library=library,
                  native_options=("--enable-filter=scale",))
