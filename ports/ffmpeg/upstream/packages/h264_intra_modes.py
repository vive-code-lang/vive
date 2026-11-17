from h26x.intra_modes.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots

package = Package("intra-modes", "h26x/intra_modes/ffmpeg.patch", "libavcodec/h264_parse",
                  roots(ROOTS), external_archive(library), FLAGS)
