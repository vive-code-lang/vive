from avfilter.v360.build import FILTER, ROOTS, library
from . import Package

package = Package(feature="v360", patch="avfilter/v360/ffmpeg.patch", caller="libavfilter/vf_v360",
                  roots=ROOTS, library=library, native_options=(FILTER,))
