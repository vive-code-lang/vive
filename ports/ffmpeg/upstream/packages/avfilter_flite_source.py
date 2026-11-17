from avfilter.flite_source.build import FILTER, ROOTS, library
from . import Package

CALLER = "libavfilter/asrc_flite"
package = Package(feature="flite-source", patch="avfilter/flite_source/ffmpeg.patch",
                  caller=CALLER, roots=ROOTS, library=library, native_options=(FILTER,),
                  caller_conditions=((CALLER, "CONFIG_FLITE_FILTER"),))
