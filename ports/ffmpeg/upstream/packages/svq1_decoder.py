from svq1_decoder.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots

package = Package("svq1-decoder", "svq1_decoder/ffmpeg.patch", "libavcodec/svq1dec",
                  roots(ROOTS), external_archive(library), FLAGS)
