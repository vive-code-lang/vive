from mxf.common.build import ROOTS, FLAGS, library
from . import Package, external_archive, roots


package = Package("mxf-common", "mxf/common/ffmpeg.patch", "libavformat/mxf",
                  roots(ROOTS), external_archive(library), FLAGS)
