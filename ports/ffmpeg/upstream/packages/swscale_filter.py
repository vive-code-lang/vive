from swscale.filter_plan.build import AXIS, REDUCE, library
from . import Package

package = Package(feature="swscale-filter", patch="swscale/filter_plan/ffmpeg.patch",
                  caller="libswscale/utils", roots=(*AXIS, *REDUCE), library=library,
                  native_options=("--enable-filter=scale,format",))
