from h26x.vvc_palette.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-palette", "h26x/vvc_palette/ffmpeg.patch", "libavcodec/vvc/ctu",
                  ROOTS, library, FLAGS)
