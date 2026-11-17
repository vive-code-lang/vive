from h26x.hevc_slice_header.build import ROOTS, library
from . import Package


package = Package("hevc-slice-header", "h26x/hevc_slice_header/ffmpeg.patch", "libavcodec/hevc/hevcdec",
                  ROOTS, library, ("--enable-decoder=hevc", "--enable-parser=hevc", "--enable-demuxer=hevc",
                                   "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5"))
