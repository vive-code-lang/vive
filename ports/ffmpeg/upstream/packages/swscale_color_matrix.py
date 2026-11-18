from swscale.color_matrix.build import ROOTS, library
from . import Package

package = Package(feature="sws-matrix", patch="swscale/color_matrix/ffmpeg.patch",
                  caller="libswscale/csputils", roots=ROOTS, library=library,
                  native_options=("--enable-filter=scale,format",))
