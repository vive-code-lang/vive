from vp9.motion.build import ROOTS, library
from . import Package

package = Package("vp9-motion", "vp9/motion/ffmpeg.patch", "libavcodec/vp9mvs", ROOTS, library,
                  ("--enable-decoder=vp9", "--enable-demuxer=ivf,matroska"))
