"""The registered MJPEG start-of-frame callback and format negotiation."""
from mjpeg.frame_header.build import ROOTS, library
from . import Package


package = Package("mjpeg-sof", "mjpeg/frame_header/ffmpeg.patch", "libavcodec/mjpegdec",
                  ROOTS, library, ("--enable-decoder=mjpeg,mjpegb,mxpeg,jpegls,thp",
                                   "--enable-demuxer=mjpeg", "--enable-parser=mjpeg"))
