"""Shared wavelet decomposition and reconstruction in the built-in JPEG 2000 codecs."""
from jpeg2000.wavelet.build import NATIVE, ROOTS
from . import Package


def library(link, native, cc, runtime):
    return NATIVE.build(link, runtime.parent, native, cc, False)


package = Package("j2k-wavelet", "jpeg2000/wavelet/ffmpeg.patch", "libavcodec/jpeg2000dwt",
                  ROOTS, library, ("--enable-encoder=jpeg2000", "--enable-decoder=jpeg2000"))
