from swscale.bayer.build import ROOTS, library
from . import Package

package = Package(feature="swscale-bayer", patch="swscale/bayer/ffmpeg.patch",
                  caller="libswscale/swscale_unscaled", roots=ROOTS, library=library,
                  native_options=("--enable-filter=scale",))
