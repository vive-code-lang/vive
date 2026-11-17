from h26x.vvc_cabac_prediction.build import ROOTS, library
from . import Package

package = Package(feature="vvc-cabac-prediction", patch="h26x/vvc_cabac_prediction/ffmpeg.patch",
                  caller="libavcodec/vvc/cabac", roots=ROOTS, library=library,
                  native_options=("--enable-decoder=vvc",))
