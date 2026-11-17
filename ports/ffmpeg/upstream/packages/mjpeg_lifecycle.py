"""Initialize, flush and close the registered MJPEG decoder and build its Huffman tables."""
from mjpeg.lifecycle.build import HUFFMAN, ROOTS, library
from . import Package


package = Package("mjpeg-lifecycle", "mjpeg/lifecycle/ffmpeg.patch", "libavcodec/mjpegdec",
                  ROOTS, library, ("--enable-decoder=mjpeg,mjpegb,mxpeg,smvjpeg,amv,jpegls,thp",
                                   "--enable-demuxer=mjpeg", "--enable-parser=mjpeg"),
                  additional_callers=(("libavcodec/mjpegdec_common", HUFFMAN),))
