from h26x.vvc_progress.build import ROOTS, library
from . import Package

package = Package(feature="vvc-progress", patch="h26x/vvc_progress/ffmpeg.patch",
                  caller="libavcodec/vvc/refs", roots=ROOTS, library=library,
                  native_options=("--enable-decoder=vvc",), native_patches=("native-detach-listener.patch",))
