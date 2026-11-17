from swscale.registered.build import HORIZONTAL, PLANES, VERTICAL, library
from . import Package

package = Package(feature="swscale", patch="swscale/registered/ffmpeg.patch",
                  caller="libswscale/swscale_unscaled", roots=PLANES, library=library,
                  additional_callers=(("libswscale/swscale", HORIZONTAL), ("libswscale/output", VERTICAL)),
                  native_options=("--enable-filter=scale,format",),
                  native_patches=("bottom-slices.patch",))
