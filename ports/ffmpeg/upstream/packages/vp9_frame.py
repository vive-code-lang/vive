from vp9.frame.build import ROOTS, library
from . import Package

package = Package("vp9-frame", "vp9/frame/ffmpeg.patch", "libavcodec/vp9", ROOTS, library,
                  ("--enable-decoder=vp9", "--enable-demuxer=ivf,matroska"),
                  native_patches=("tile-allocation.patch",))
