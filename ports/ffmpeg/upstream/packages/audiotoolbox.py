import sys
from audiotoolbox.build import FLAGS, ROOTS, library
from . import Package, external_archive, roots


packages = (Package("audiotoolbox", "audiotoolbox/ffmpeg.patch", "libavcodec/audiotoolboxdec",
                    roots(ROOTS), external_archive(library), tuple(FLAGS)),) if sys.platform == "darwin" else ()
