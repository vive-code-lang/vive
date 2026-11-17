from avutil.string_storage.build import ROOTS, library
from . import Package


package = Package("avstorage", "avutil/string_storage/ffmpeg.patch", "libavutil/avstring",
                  ROOTS, library, ())
