from tpel.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots

package = Package("tpel", "tpel/ffmpeg.patch", "libavcodec/tpeldsp", roots(ROOTS), external_archive(library), FLAGS)
