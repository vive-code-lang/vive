from avutil.timestamp_text.build import ROOTS, library
from . import Package


package = Package("timestamp", "avutil/timestamp_text/ffmpeg.patch", "libavutil/timestamp", ROOTS, library)
