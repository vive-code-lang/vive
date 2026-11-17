from avfilter.frequency_shift.build import FILTERS, ROOTS, library
from . import Package, roots

package = Package(feature="frequency-shift", patch="avfilter/frequency_shift/ffmpeg.patch",
                  caller="libavfilter/af_afreqshift", roots=roots(ROOTS),
                  library=library, native_options=(FILTERS,))
