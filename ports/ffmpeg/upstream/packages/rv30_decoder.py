from rv30_decoder.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots


package = Package("rv30-decoder", "rv30_decoder/ffmpeg.patch", "libavcodec/rv30",
                  roots(ROOTS), external_archive(library), FLAGS)
