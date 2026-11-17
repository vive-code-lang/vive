from avfilter.flite_source.build import ROOTS, library
from . import Package

CALLER = "libavfilter/asrc_flite"
package = Package(feature="flite-source", patch="avfilter/flite_source/ffmpeg.patch",
                  caller=CALLER, roots=ROOTS, library=library,
                  caller_conditions=((CALLER, "CONFIG_FLITE_FILTER"),))
