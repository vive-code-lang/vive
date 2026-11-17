from swscale.frame.build import FRAME, RANGE, library
from . import Package

package = Package(feature="sws-frame", patch="swscale/frame/ffmpeg.patch",
                  caller="libswscale/swscale", roots=FRAME, library=library,
                  additional_callers=(("libswscale/utils", RANGE),),
                  native_options=("--enable-filter=scale",),
                  native_patches=("slice-contract.patch",))
