from swscale.slices.build import ROOTS, library
from . import Package

package = Package(feature="sws-slices", patch="swscale/slices/ffmpeg.patch",
                  caller="libswscale/slice", roots=ROOTS, library=library,
                  native_options=("--enable-filter=scale",))
