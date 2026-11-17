from h26x.hevc_pps.build import ROOTS, library
from . import Package


package = Package("hevc-pps", "h26x/hevc_pps/ffmpeg.patch", "libavcodec/hevc/ps", ROOTS, library,
                  ("--enable-decoder=hevc", "--enable-parser=hevc", "--enable-demuxer=hevc",
                   "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5"))
