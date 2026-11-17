from avfilter.video_datascope.build import FILTER, ROOTS, library
from . import Package

package = Package(feature="video-datascope", patch="avfilter/video_datascope/ffmpeg.patch",
                  caller="libavfilter/vf_datascope", roots=ROOTS, library=library, native_options=(FILTER,))
