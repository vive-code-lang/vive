from h26x.vvc_intra_modes.build import EDGE, FLAGS, MODES, library
from . import Package


package = Package("vvc-intra-modes", "h26x/vvc_intra_modes/ffmpeg.patch", "libavcodec/vvc/intra_utils",
                  (*MODES, *EDGE), library, FLAGS)
