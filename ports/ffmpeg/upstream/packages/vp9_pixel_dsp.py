from vp9.pixel_dsp.build import ROOTS, library
from . import Package

package = Package("vp9-pixel-dsp", "vp9/pixel_dsp/ffmpeg.patch", "libavcodec/vp9dsp", ROOTS, library,
                  ("--enable-decoder=vp9", "--enable-demuxer=ivf,matroska"))
