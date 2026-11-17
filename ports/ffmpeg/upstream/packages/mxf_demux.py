from mxf.demux.build import ROOTS, FLAGS, library
from . import Package, external_archive, roots


package = Package("mxf-demux", "mxf/demux/ffmpeg.patch", "libavformat/mxfdec",
                  roots(ROOTS), external_archive(library), FLAGS)
