from rv40_decoder.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots


package = Package("rv40-decoder", "rv40_decoder/ffmpeg.patch", "libavcodec/rv40",
                  roots(ROOTS), external_archive(library), FLAGS)
