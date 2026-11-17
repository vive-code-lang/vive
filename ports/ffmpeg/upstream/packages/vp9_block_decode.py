from vp9.block_decode.build import ROOTS, library
from . import Package

package = Package("vp9-block-decode", "vp9/block_decode/ffmpeg.patch", "libavcodec/vp9block", ROOTS, library,
                  ("--enable-decoder=vp9", "--enable-demuxer=ivf,matroska"))
