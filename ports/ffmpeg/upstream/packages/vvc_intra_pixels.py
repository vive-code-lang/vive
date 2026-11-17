from h26x.vvc_intra_pixels.build import FLAGS, GROUPS, MATRIX_ADDRESS, library
from . import Package

package = Package("vvc-intra-pixels", "h26x/vvc_intra_pixels/ffmpeg.patch", "libavcodec/vvc/dsp",
                  tuple(name for roots in GROUPS.values() for name in roots), library, FLAGS,
                  additional_callers=(("libavcodec/vvc/data", (MATRIX_ADDRESS,)),))
