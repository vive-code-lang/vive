from h26x.vvc_dpb.build import ROOTS, library
from . import Package

package = Package(feature="vvc-dpb", patch="h26x/vvc_dpb/ffmpeg.patch",
                  caller="libavcodec/vvc/refs", roots=ROOTS, library=library,
                  native_patches=("native-current-reference.patch",), native_options=("--enable-decoder=vvc",))
