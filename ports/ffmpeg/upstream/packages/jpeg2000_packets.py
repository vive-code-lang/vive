"""JPEG 2000 packet and codestream readers in the registered decoder and parser."""
from jpeg2000.packets.build import DECODER, PARSER, NATIVE
from . import Package


def library(link, native, cc, runtime):
    return NATIVE.build(link, runtime.parent, native, cc, False)


package = Package("j2k-packets", "jpeg2000/packets/ffmpeg.patch", "libavcodec/jpeg2000dec",
                  DECODER, library, ("--enable-decoder=jpeg2000", "--enable-parser=jpeg2000"),
                  additional_callers=(("libavcodec/jpeg2000_parser", PARSER),))
