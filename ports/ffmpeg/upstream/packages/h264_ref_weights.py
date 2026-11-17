from h26x.ref_weights.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots

package = Package("ref-weights", "h26x/ref_weights/ffmpeg.patch", "libavcodec/h264_parse",
                  roots(ROOTS), external_archive(library), FLAGS)
