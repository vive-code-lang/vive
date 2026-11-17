from svq3_macroblock.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots


package = Package("svq3-macroblock", "svq3_macroblock/ffmpeg.patch", "libavcodec/svq3",
                  roots(ROOTS), external_archive(library), FLAGS)
