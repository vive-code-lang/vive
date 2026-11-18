from mpeg4video.build import COMMON, library
from . import Package


package = Package("mp4v", "mpeg4video/ffmpeg.patch", "libavcodec/mpeg4video", COMMON, library,
                  ("--enable-decoder=mpeg4", "--enable-encoder=mpeg4", "--enable-parser=mpeg4video"))
