from h26x.vvc_deblock_pixels.build import FLAGS, ROOTS, library
from . import Package

package = Package("vvc-deblock-pixels", "h26x/vvc_deblock_pixels/ffmpeg.patch", "libavcodec/vvc/dsp",
                  ROOTS, library, FLAGS)
