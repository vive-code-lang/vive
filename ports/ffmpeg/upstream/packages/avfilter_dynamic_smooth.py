from avfilter.dynamic_smooth.build import ROOTS, library
from . import Package

package = Package(feature="dynamic-smooth", patch="avfilter/dynamic_smooth/ffmpeg.patch",
                  caller="libavfilter/af_adynamicsmooth", roots=ROOTS, library=library,
                  native_options=("--enable-filter=adynamicsmooth",))
