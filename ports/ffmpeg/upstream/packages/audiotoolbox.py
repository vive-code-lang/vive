import sys
from audiotoolbox.build import CODECS, FLAGS, ROOTS, library
from . import Package, external_archive, roots


packages = (Package("audiotoolbox", "audiotoolbox/ffmpeg.patch", "libavcodec/audiotoolboxdec",
                    roots(ROOTS), external_archive(library), tuple(FLAGS),
                    caller_conditions=tuple(("libavcodec/audiotoolboxdec", f"CONFIG_{codec.upper()}_AT_DECODER")
                                            for codec in CODECS)),) if sys.platform == "darwin" else ()
