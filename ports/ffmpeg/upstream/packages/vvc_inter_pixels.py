from h26x.vvc_inter_pixels.build import GROUPS, library
from h26x.vvc_intra_pixels.build import FLAGS
from . import Package

package = Package("vvc-inter-pixels", "h26x/vvc_inter_pixels/ffmpeg.patch", "libavcodec/vvc/dsp",
                  tuple(name for names in GROUPS.values() for name in names), library, FLAGS)
