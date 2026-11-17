from swscale.filter_setup.build import ROOTS, library
from . import Package

package = Package(feature="swscale-setup", patch="swscale/filter_setup/ffmpeg.patch",
                  caller="libswscale/utils", roots=ROOTS, library=library,
                  native_options=("--enable-filter=scale,format",))
