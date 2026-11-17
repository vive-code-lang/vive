from avutil.strings.build import ROOTS, library
from . import Package


package = Package("avstrings", "avutil/strings/ffmpeg.patch", "libavutil/avstring", ROOTS,
                  library, ())
