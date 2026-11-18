"""Opt-in JPEG 2000 geometry provider for focused qualification."""
from jpeg2000.geometry.build import NATIVE, ROOTS
from upstream.packages import Package


def library(link, native, cc, runtime):
    return NATIVE.build(link, runtime.parent, native, cc, False)


package = Package("j2k-geometry", "jpeg2000/geometry/ffmpeg.patch", "libavcodec/jpeg2000",
                  ROOTS, library, ("--enable-encoder=jpeg2000", "--enable-decoder=jpeg2000"))
