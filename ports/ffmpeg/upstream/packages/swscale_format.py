from swscale.format.build import COLOR, FRAMES, PIXELS, library
from . import Package

package = Package(feature="swscale-format", patch="swscale/format/ffmpeg.patch",
                  caller="libswscale/format", roots=FRAMES, library=library,
                  configured_roots=tuple(("CONFIG_UNSTABLE", root) for root in PIXELS + COLOR),
                  native_options=("--enable-filter=scale",))
