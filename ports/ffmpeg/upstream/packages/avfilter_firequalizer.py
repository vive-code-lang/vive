from avfilter.firequalizer.build import FILTER, ROOTS, library
from . import Package, roots

package = Package(feature='firequalizer', patch='avfilter/firequalizer/ffmpeg.patch',
                  caller='libavfilter/af_firequalizer', roots=roots(ROOTS), library=library,
                  native_options=(FILTER,))
