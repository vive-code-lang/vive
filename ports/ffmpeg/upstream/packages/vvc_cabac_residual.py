from h26x.vvc_cabac_residual.build import ROOTS, library
from . import Package

package = Package(feature="vvc-cabac-residual", patch="h26x/vvc_cabac_residual/ffmpeg.patch",
                  caller="libavcodec/vvc/cabac", roots=ROOTS, library=library,
                  native_options=("--enable-decoder=vvc",))
