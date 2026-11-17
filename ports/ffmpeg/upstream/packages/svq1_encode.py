from svq1_encode.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots


package = Package("svq1-encode", "svq1_encode/ffmpeg.patch", "libavcodec/svq1enc",
                  roots(ROOTS), external_archive(library), FLAGS)
