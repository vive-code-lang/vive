from mjpeg.writer.build import ROOTS, library
from . import Package


package = Package("mjpeg-writer", "mjpeg/writer/ffmpeg.patch", "libavcodec/mjpegenc_common",
                  ROOTS, library, ("--enable-encoder=mjpeg,amv,ljpeg",))
