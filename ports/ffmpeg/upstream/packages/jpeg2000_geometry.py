"""JPEG 2000 geometry for the registered encoder and decoder."""
from jpeg2000.geometry.build import NATIVE, ROOTS
from . import Package


def library(link, native, cc, runtime):
    return NATIVE.build(link, runtime.parent, native, cc, False)


package = Package("j2k-geometry", "jpeg2000/geometry/ffmpeg.patch", "libavcodec/jpeg2000",
                  ROOTS, library, ("--enable-encoder=jpeg2000", "--enable-decoder=jpeg2000"))
