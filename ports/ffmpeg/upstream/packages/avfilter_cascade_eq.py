from avfilter.cascade_eq.build import FILTERS, ROOTS, library
from . import Package

package = Package(feature="cascade-eq", patch="avfilter/cascade_eq/ffmpeg.patch",
                  caller="libavfilter/af_asupercut", roots=ROOTS["cut"],
                  additional_callers=(("libavfilter/af_atilt", ROOTS["tilt"]),),
                  library=library, native_options=(FILTERS,))
