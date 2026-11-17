from avutil.hdr_plus.build import FLAGS, ROOTS, library
from . import Package

package = Package("hdr-plus", "avutil/hdr_plus/ffmpeg.patch", "libavutil/hdr_dynamic_metadata",
                  ROOTS, library, FLAGS)
