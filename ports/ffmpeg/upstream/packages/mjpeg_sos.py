from mjpeg.scan_header.build import ROOTS, library
from . import Package


package = Package("mjpeg-sos", "mjpeg/scan_header/ffmpeg.patch", "libavcodec/mjpegdec",
                  ROOTS, library, ("--enable-decoder=mjpeg,jpegls,mjpegb,media100,thp",))
