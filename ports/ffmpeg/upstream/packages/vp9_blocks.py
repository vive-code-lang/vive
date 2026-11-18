from vp9.blocks.build import ROOTS, library
from . import Package

package = Package("vp9-blocks", "vp9/blocks/ffmpeg.patch", "libavcodec/vp9", ROOTS, library,
                  ("--enable-decoder=vp9", "--enable-demuxer=ivf,matroska"))
