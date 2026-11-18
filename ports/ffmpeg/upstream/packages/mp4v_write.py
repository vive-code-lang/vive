from mpeg4video.encoding.build import CLOCK, TABLES, library
from . import Package


package = Package("mp4v-write", "mpeg4video/encoding/ffmpeg.patch", "libavcodec/mpeg4videoenc",
                  CLOCK + TABLES, library, ("--enable-encoder=mpeg4",))
