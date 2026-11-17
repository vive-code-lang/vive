from avfilter.frame_metadata.build import FLAGS, NAMES, library
from . import Package

package = Package(
    feature="frame-metadata", patch="avfilter/frame_metadata/ffmpeg.patch",
    caller="libavfilter/f_metadata", roots=NAMES, library=library,
    native_options=(FLAGS,),
)
