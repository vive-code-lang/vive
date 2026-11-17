from avfilter.frame_permissions.build import FILTERS, NAMES, library
from . import Package

package = Package(
    feature="frame-permissions", patch="avfilter/frame_permissions/ffmpeg.patch",
    caller="libavfilter/f_perms", roots=NAMES, library=library,
    native_options=(FILTERS,),
)
