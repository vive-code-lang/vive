"""MxPEG marker processing, reference frames and macroblock completion."""
from mjpeg.mxpeg.build import ROOTS, library
from . import Package

package = Package("mxpeg", "mjpeg/mxpeg/ffmpeg.patch", "libavcodec/mxpegdec", ROOTS, library,
                  ("--enable-decoder=mxpeg,mjpeg", "--enable-demuxer=mxg"))
