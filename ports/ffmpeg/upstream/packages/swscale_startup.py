from swscale.startup.build import ROOTS, library
from . import Package

package = Package(feature="sws-startup", patch="swscale/startup/ffmpeg.patch",
                  caller="libswscale/swscale", roots=ROOTS, library=library,
                  native_options=("--enable-filter=scale",))
