from mjpeg.lossless_scan.build import ROOTS, library
from . import Package


package = Package("mjpeg-lossless", "mjpeg/lossless_scan/ffmpeg.patch", "libavcodec/mjpegdec",
                  ROOTS, library, ("--enable-decoder=mjpeg,tiff", "--enable-encoder=ljpeg",
                                   "--enable-parser=mjpeg"))
