from swscale.gamma.build import ROOTS, library
from . import Package

package = Package(feature="swscale-gamma", patch="swscale/gamma/ffmpeg.patch",
                  caller="libswscale/gamma", roots=ROOTS, library=library,
                  native_options=("--enable-filter=scale",))
