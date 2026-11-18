from avfilter.visualize_ahistogram.build import FILTER, ROOTS, library
from . import Package

package = Package(feature="ahistogram", patch="avfilter/visualize_ahistogram/ffmpeg.patch",
                  caller="libavfilter/avf_ahistogram", roots=ROOTS, library=library, native_options=(FILTER,))
