from mjpeg.parser.build import ROOTS, library
from . import Package


package = Package("mjpeg-parser", "mjpeg/parser/ffmpeg.patch", "libavcodec/mjpeg_parser",
                  ROOTS, library, ("--enable-parser=mjpeg",))
