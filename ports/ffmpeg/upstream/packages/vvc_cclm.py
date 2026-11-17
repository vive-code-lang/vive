from h26x.vvc_cclm.build import ROOTS, library
from h26x.vvc_intra_pixels.build import FLAGS
from . import Package

package = Package("vvc-cclm", "h26x/vvc_cclm/ffmpeg.patch", "libavcodec/vvc/dsp", ROOTS, library, FLAGS)
