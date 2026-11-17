from avutil.scan.build import ROOTS, library
from . import Package


package = Package("scanf", "avutil/scan/ffmpeg.patch", "libavutil/avsscanf", ROOTS, library)
