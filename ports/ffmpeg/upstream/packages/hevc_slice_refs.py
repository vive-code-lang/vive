from h26x.hevc_slice_refs.build import ROOTS, library
from . import Package


package = Package("hevc-slice-refs", "h26x/hevc_slice_refs/ffmpeg.patch", "libavcodec/hevc/hevcdec",
                  ROOTS, library, ("--enable-decoder=hevc", "--enable-parser=hevc", "--enable-demuxer=hevc",
                                   "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5"))
