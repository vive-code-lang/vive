from avfilter.video_vectorscope.build import FILTER, ROOTS, library
from . import Package

package = Package(feature="video-vectorscope", patch="avfilter/video_vectorscope/ffmpeg.patch",
                  caller="libavfilter/vf_vectorscope", roots=ROOTS, library=library, native_options=(FILTER,))
