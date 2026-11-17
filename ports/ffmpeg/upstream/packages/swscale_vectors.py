from swscale.vectors.build import ROOTS, library
from . import Package

package = Package(feature="swscale-vectors", patch="swscale/vectors/ffmpeg.patch",
                  caller="libswscale/utils", roots=ROOTS, library=library,
                  native_options=("--enable-filter=scale,format",))
