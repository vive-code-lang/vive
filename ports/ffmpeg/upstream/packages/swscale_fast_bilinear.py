from swscale.fast_bilinear.build import library
from . import Package

VSX = ("ARCH_PPC", "HAVE_VSX", "!HAVE_BIGENDIAN")

package = Package(feature="swscale-fast-bilinear", patch="swscale/fast_bilinear/ffmpeg.patch",
                  caller="libswscale/hscale_fast_bilinear", roots=("sws_fast_bilinear",), library=library,
                  caller_features=(("libswscale/hscale_fast_bilinear", "HAVE_MMXEXT_INLINE", ("sws_fast_segments",)),
                                   ("libswscale/ppc/swscale_vsx", VSX, ("sws_fast_vsx",))),
                  caller_conditions=(("libswscale/ppc/swscale_vsx", VSX),),
                  native_options=("--enable-filter=scale",))
