from swscale.row_descriptors.build import HORIZONTAL, VERTICAL, library
from . import Package

package = Package(feature="sws-rows", patch="swscale/row_descriptors/ffmpeg.patch",
                  caller="libswscale/hscale", roots=HORIZONTAL, library=library,
                  additional_callers=(("libswscale/vscale", VERTICAL),),
                  native_options=("--enable-filter=scale,format",))
