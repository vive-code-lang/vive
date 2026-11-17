from avfilter.v360.build import FILTER, ROOTS, library
from . import Package

package = Package(feature="v360", patch="avfilter/v360/ffmpeg.patch", caller="libavfilter/vf_v360",
                  roots=tuple(root for root in ROOTS if root != "v360_kernel"), library=library,
                  native_options=(FILTER,),
                  additional_callers=(("libavfilter/checked_v360_map_plane", ("v360_kernel",)),))
