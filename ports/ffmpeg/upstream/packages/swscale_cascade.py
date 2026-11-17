from swscale.cascade.build import ROOTS, library
from . import Package

package = Package(feature="swscale-cascade", patch="swscale/cascade/ffmpeg.patch",
                  caller="libswscale/utils", roots=ROOTS, library=library,
                  native_options=("--enable-filter=scale,format",))
