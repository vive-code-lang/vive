from swscale.pixel_tables.build import ROOTS, library
from . import Package

package = Package(feature="swscale-pixel-tables", patch="swscale/pixel_tables/ffmpeg.patch",
                  caller="libswscale/swscale", roots=ROOTS, library=library,
                  native_options=("--enable-filter=scale,format",))
