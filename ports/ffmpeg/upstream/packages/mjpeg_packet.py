from mjpeg.packet.build import ROOTS, library
from . import Package


package = Package("mjpeg-packet", "mjpeg/packet/ffmpeg.patch", "libavcodec/mjpegdec",
                  ROOTS, library, ("--enable-decoder=mjpeg,jpegls,mjpegb,media100,thp",))
