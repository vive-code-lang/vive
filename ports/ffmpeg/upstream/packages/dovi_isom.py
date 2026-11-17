from avformat.dovi_isom.build import FLAGS, ROOTS, library
from . import Package

package = Package("dovi-isom", "avformat/dovi_isom/ffmpeg.patch", "libavformat/dovi_isom",
                  ROOTS, library, FLAGS)
