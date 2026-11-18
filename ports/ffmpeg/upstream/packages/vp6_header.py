"""The shared registered VP6, VP6F and VP6A packet header."""
from vp6.build import library
from . import Package


package = Package("vp6header", "vp6/ffmpeg.patch", "libavcodec/vp6", ("vp6_frame_header",),
                  library, ("--enable-decoder=vp6,vp6f,vp6a", "--enable-demuxer=avi,flv,ea"))
