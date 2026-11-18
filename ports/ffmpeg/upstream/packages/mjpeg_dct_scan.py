from mjpeg.dct_scan.build import ROOTS, library
from . import Package


package = Package("mjpeg-dct-scan", "mjpeg/dct_scan/ffmpeg.patch", "libavcodec/mjpegdec",
                  ROOTS, library,
                  ("--enable-decoder=mjpeg,mjpegb,media100,mxpeg,thp,amv,jpegls",
                   "--enable-demuxer=mxg,thp", "--enable-parser=mjpeg"))
