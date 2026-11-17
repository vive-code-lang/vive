"""The JPEG-LS-specific callbacks share the registered MJPEG front end."""
from mjpeg.jpegls_decode.build import ROOTS, library
from . import Package


package = Package("jpegls-decode", "mjpeg/jpegls_decode/ffmpeg.patch", "libavcodec/jpeglsdec",
                  ROOTS, library, ("--enable-decoder=jpegls",))
