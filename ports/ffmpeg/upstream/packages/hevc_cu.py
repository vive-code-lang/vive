from h26x.hevc_cu.build import ROOTS, library
from . import Package


package = Package("hevc-cu", "h26x/hevc_cu/ffmpeg.patch", "libavcodec/hevc/hevcdec", ROOTS, library,
                  ("--enable-decoder=hevc", "--enable-parser=hevc", "--enable-demuxer=hevc",
                   "--enable-muxer=rawvideo,framecrc", "--enable-encoder=rawvideo"))
