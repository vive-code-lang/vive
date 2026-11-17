from swscale.schedule.build import ROOTS, library
from . import Package

package = Package(feature="sws-schedule", patch="swscale/schedule/ffmpeg.patch",
                  caller="libswscale/swscale", roots=ROOTS, library=library,
                  native_options=("--enable-filter=scale",))
