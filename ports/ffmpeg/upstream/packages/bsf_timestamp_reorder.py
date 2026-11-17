from bsf.timestamp_reorder.build import ROOTS, library
from . import Package

package = Package(feature="dts2pts", patch="bsf/timestamp_reorder/ffmpeg.patch",
                  caller="libavcodec/bsf/dts2pts", roots=ROOTS, library=library,
                  native_options=("--enable-bsf=dts2pts",))
