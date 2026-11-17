from rv34_vectors.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots


package = Package("rv34-vectors", "rv34_vectors/ffmpeg.patch", "libavcodec/rv34",
                  roots(ROOTS), external_archive(library), FLAGS)
