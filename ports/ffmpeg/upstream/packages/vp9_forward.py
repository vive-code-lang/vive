from vp9.forward.build import ROOTS, library
from . import Package

package = Package("vp9-forward", "vp9/forward/ffmpeg.patch", "libavcodec/vp9", ROOTS, library,
                  ("--enable-decoder=vp9", "--enable-demuxer=ivf,matroska"))
