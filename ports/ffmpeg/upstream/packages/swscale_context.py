from swscale.context.build import ROOTS, library
from . import Package

package = Package(feature="swscale-context", patch="swscale/context/ffmpeg.patch",
                  caller="libswscale/utils", roots=ROOTS, library=library,
                  native_options=("--enable-filter=scale,format",))
