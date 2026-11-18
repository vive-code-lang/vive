from avfilter.declick.build import FILTERS, ROOTS, library
from . import Package

package = Package(feature="declick", patch="avfilter/declick/ffmpeg.patch",
                  caller="libavfilter/af_adeclick", roots=ROOTS, library=library, native_options=(FILTERS,))
