from avformat.context_core.build import ROOTS, library
from . import Package

package = Package("format-core", "avformat/context_core/ffmpeg.patch",
                  "libavformat/avformat", ROOTS, library)
