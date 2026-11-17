from avfilter.emphasis.build import FILTER, ROOTS, library
from . import Package

package = Package(feature="emphasis", patch="avfilter/emphasis/ffmpeg.patch",
                  caller="libavfilter/af_aemphasis", roots=tuple(root for roots in ROOTS.values() for root in roots),
                  library=library, native_options=(FILTER,))
