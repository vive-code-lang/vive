from vp9.modes.build import ROOTS, library
from . import Package

package = Package("vp9-modes", "vp9/modes/ffmpeg.patch", "libavcodec/vp9block", ROOTS, library,
                  ("--enable-decoder=vp9", "--enable-demuxer=ivf,matroska"))
