from mjpeg.smv.build import ROOTS, library
from . import Package


package = Package("mjpeg-smv", "mjpeg/smv/ffmpeg.patch", "libavcodec/mjpegdec",
                  ROOTS, library, ("--enable-decoder=smvjpeg", "--enable-demuxer=wav"))
