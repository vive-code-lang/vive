from bsf.setts.build import ROOTS, library
from . import Package

package = Package(feature="bsf-setts", patch="bsf/setts/ffmpeg.patch",
                  caller="libavcodec/bsf/setts", roots=ROOTS, library=library,
                  native_options=("--enable-bsf=setts",))
