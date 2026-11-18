from h26x.vvc_deblock_strength.build import FLAGS, ROOTS, library
from . import Package


package = Package("vvc-deblock-strength", "h26x/vvc_deblock_strength/ffmpeg.patch", "libavcodec/vvc/filter", ROOTS, library, FLAGS)
