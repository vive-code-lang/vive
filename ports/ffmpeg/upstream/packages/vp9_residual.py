from vp9.residual.build import ROOTS, library
from . import Package

package = Package("vp9-residual", "vp9/residual/ffmpeg.patch", "libavcodec/vp9block", ROOTS, library,
                  ("--enable-decoder=vp9", "--enable-demuxer=ivf,matroska"))
