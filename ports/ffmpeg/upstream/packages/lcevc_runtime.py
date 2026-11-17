from h26x.lcevc_runtime.build import ROOTS, library
from . import Package

package = Package(feature="lcevc-runtime", patch="h26x/lcevc_runtime/ffmpeg.patch",
                  caller="libavcodec/lcevcdec", roots=ROOTS, library=library,
                  caller_conditions=(("libavcodec/lcevcdec", "CONFIG_LIBLCEVC_DEC"),),
                  native_patches=("native-shutdown.patch",))
