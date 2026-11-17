"""Avid, JPEG application markers and comments in the original MJPEG decoder."""
from mjpeg.metadata.build import ROOTS, library
from . import Package


package = Package("mjpeg-metadata", "mjpeg/metadata/ffmpeg.patch", "libavcodec/mjpegdec",
                  ROOTS, library, ("--enable-decoder=mjpeg,mjpegb,mxpeg,jpegls,thp",
                                   "--enable-demuxer=mjpeg", "--enable-parser=mjpeg"))
