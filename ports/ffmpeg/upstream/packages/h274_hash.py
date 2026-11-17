from h26x.h274_hash.build import FLAGS, LIFETIME, PLANES, library
from . import Package


package = Package("h274-hash", "h26x/h274_hash/ffmpeg.patch", "libavcodec/h274",
                  (*LIFETIME, *PLANES), library, FLAGS)
