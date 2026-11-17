from avfilter.hdcd.build import FILTER, ROOTS, library
from . import Package

package = Package(feature="hdcd", patch="avfilter/hdcd/ffmpeg.patch",
                  caller="libavfilter/af_hdcd", roots=ROOTS, library=library, native_options=(FILTER,))
