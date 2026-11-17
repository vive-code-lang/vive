from swscale.grid.build import ROOTS, library
from . import Package

package = Package(feature="swscale-grid", patch="swscale/grid/ffmpeg.patch",
                  caller="libswscale/utils", roots=ROOTS, library=library,
                  native_options=("--enable-filter=scale,format",))
