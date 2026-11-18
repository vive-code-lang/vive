from avfilter.null_sink.build import FILTERS, ROOTS, library
from . import Package

package = Package(feature="null-sink", patch="avfilter/null_sink/ffmpeg.patch", caller="libavfilter/asink_anullsink",
                  roots=ROOTS, additional_callers=(("libavfilter/vsink_nullsink", ROOTS),),
                  library=library, native_options=(FILTERS,))
