from avfilter.lcevc.build import ROOTS, library
from . import Package

CALLER = "libavfilter/vf_lcevc"
package = Package(feature="lcevc-filter", patch="avfilter/lcevc/ffmpeg.patch",
                  caller=CALLER, roots=ROOTS, library=library,
                  caller_conditions=((CALLER, "CONFIG_LCEVC_FILTER"),))
