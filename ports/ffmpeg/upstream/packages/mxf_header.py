from mxf.header.build import ROOTS, FLAGS, library
from . import Package, external_archive, roots


package = Package("mxf-header", "mxf/header/ffmpeg.patch", "libavformat/mxfdec",
                  roots(ROOTS), external_archive(library), FLAGS)
