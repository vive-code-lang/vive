from mxf.partition.build import ROOTS, FLAGS, library
from . import Package, external_archive, roots


package = Package("mxf-partition", "mxf/partition/ffmpeg.patch", "libavformat/mxfdec",
                  roots(ROOTS), external_archive(library), FLAGS)
