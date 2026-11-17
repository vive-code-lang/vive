from avutil.text.build import ROOTS, library
from . import Package


package = Package("tokens", "avutil/text/ffmpeg.patch", "libavutil/avstring", ROOTS,
                  library, ())
