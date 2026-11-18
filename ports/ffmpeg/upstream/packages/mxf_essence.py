from mxf.essence.build import ROOTS, FLAGS, library
from . import Package, external_archive, roots


package = Package("mxf-essence", "mxf/essence/ffmpeg.patch", "libavformat/mxfdec",
                  roots(ROOTS), external_archive(library), FLAGS)
