from rv34_macroblock.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots


package = Package("rv34-macroblock", "rv34_macroblock/ffmpeg.patch", "libavcodec/rv34",
                  roots(ROOTS), external_archive(library), FLAGS)
