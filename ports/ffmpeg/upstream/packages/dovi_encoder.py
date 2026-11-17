from h26x.dovi_encoder.build import FLAGS, ROOTS, library
from . import Package

package = Package("dovi-encoder", "h26x/dovi_encoder/ffmpeg.patch", "libavcodec/dovi_rpuenc",
                  ROOTS, library, FLAGS)
