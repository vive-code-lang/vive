from avutil.dict.build import ROOTS, library
from . import Package


package = Package("dict", "avutil/dict/ffmpeg.patch", "libavutil/dict", ROOTS, library, ())
