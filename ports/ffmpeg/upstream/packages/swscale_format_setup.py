from swscale.format_setup.build import ROOTS, library
from . import Package

package = Package(feature="swscale-format-setup", patch="swscale/format_setup/ffmpeg.patch",
                  caller="libswscale/utils", roots=ROOTS, library=library,
                  native_options=("--enable-filter=scale,format",))
