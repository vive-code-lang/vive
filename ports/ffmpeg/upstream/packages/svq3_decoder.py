from svq3_decoder.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots


package = Package("svq3-decoder", "svq3_decoder/ffmpeg.patch", "libavcodec/svq3",
                  roots(ROOTS), external_archive(library), FLAGS)
