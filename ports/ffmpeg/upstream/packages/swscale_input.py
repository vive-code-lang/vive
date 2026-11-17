from swscale.input.build import ROOTS, library
from . import Package

package = Package(feature="swscale-input", patch="swscale/input/ffmpeg.patch",
                  caller="libswscale/input", roots=ROOTS, library=library,
                  native_options=("--enable-filter=scale,format",),
                  native_patches=("float-depth.patch",))
