from avutil.uuid.build import ROOTS, library
from . import Package


package = Package("uuid", "avutil/uuid/ffmpeg.patch", "libavutil/uuid", ROOTS, library)
