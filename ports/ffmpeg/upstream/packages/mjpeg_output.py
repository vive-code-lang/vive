from mjpeg.frame_output.build import ROOTS, library
from . import Package


package = Package("mjpeg-output", "mjpeg/frame_output/ffmpeg.patch", "libavcodec/mjpegdec",
                  ROOTS, library, ("--enable-decoder=mjpeg,jpegls,mjpegb,media100,thp",))
