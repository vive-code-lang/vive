from swscale.context.build import ROOTS, SINGLE, library
from . import Package

STAGES = ("CONFIG_LIBVIVE_SWSCALE_GRID", "CONFIG_LIBVIVE_SWSCALE_CASCADE", "CONFIG_LIBVIVE_SWSCALE_SETUP")

package = Package(feature="swscale-context", patch="swscale/context/ffmpeg.patch",
                  caller="libswscale/utils", roots=ROOTS, library=library,
                  caller_features=tuple(("libswscale/utils", (*STAGES, condition), SINGLE) for condition in
                                        ("!HAVE_MMXEXT_INLINE", "CONFIG_LIBVIVE_SWSCALE_FAST_BILINEAR")),
                  native_options=("--enable-filter=scale,format",))
