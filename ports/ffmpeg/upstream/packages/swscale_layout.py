from swscale.layout.build import ROOTS, library
from . import Package

package = Package(feature="sws-layout", patch="swscale/layout/ffmpeg.patch",
                  caller="libswscale/swscale_unscaled", roots=ROOTS, library=library,
                  additional_callers=(("libswscale/aarch64/swscale_unscaled", ("sws_half_chroma", "sws_chroma_alias")),),
                  caller_conditions=(("libswscale/aarch64/swscale_unscaled", "ARCH_AARCH64"),),
                  native_options=("--enable-filter=scale",))
