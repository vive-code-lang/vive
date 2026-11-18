"""Sequential and progressive DCT coefficient readers in the registered MJPEG decoder."""
from mjpeg.coefficients.build import ROOTS, library
from . import Package


package = Package("mjpeg-coefficients", "mjpeg/coefficients/ffmpeg.patch", "libavcodec/mjpegdec",
                  ROOTS, library, ("--enable-decoder=mjpeg,mjpegb,mxpeg,thp",
                                   "--enable-demuxer=mjpeg", "--enable-parser=mjpeg"))
