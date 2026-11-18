from avfilter.visualize_3d_scope.build import FILTER, ROOTS, library
from . import Package

package = Package(feature='a3dscope', patch='avfilter/visualize_3d_scope/ffmpeg.patch',
                  caller='libavfilter/avf_a3dscope', roots=ROOTS, library=library, native_options=(FILTER,))
