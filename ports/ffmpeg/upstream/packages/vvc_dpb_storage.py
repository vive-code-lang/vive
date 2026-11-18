from h26x.vvc_dpb_storage.build import ROOTS, library
from . import Package

package = Package(feature="vvc-dpb-storage", patch="h26x/vvc_dpb_storage/ffmpeg.patch",
                  caller="libavcodec/vvc/refs", roots=ROOTS, library=library,
                  native_options=("--enable-decoder=vvc",), native_patches=("native-pending-frame.patch",))
