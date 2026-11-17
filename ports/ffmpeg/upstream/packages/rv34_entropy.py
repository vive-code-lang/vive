from rv34_entropy.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots


package = Package("rv34-entropy", "rv34_entropy/ffmpeg.patch", "libavcodec/rv34",
                  roots(ROOTS), external_archive(library), FLAGS)
