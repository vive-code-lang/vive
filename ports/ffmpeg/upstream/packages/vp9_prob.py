from vp9.prob.build import ROOTS, library
from . import Package

package = Package("vp9-adapt", "vp9/prob/ffmpeg.patch", "libavcodec/vp9prob", ROOTS, library,
                  ("--enable-decoder=vp9", "--enable-demuxer=ivf,matroska"))
