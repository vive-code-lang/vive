"""JPEG 2000 image encoder registered as the built-in jpeg2000 codec."""
from jpeg2000.encoder.build import ROOTS, library
from . import Package

package = Package("j2k-encoder", "jpeg2000/encoder/ffmpeg.patch", "libavcodec/j2kenc",
                  ROOTS, library, ("--enable-encoder=jpeg2000",))
