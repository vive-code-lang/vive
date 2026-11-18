"""Packet timestamps and byte positions shared by the public AVCodec parser API."""
from parser_clock.build import ROOTS, library
from . import Package


package = Package("parser-clock", "parser_clock/ffmpeg.patch", "libavcodec/parser", ROOTS,
                  library, ("--enable-parser=mpegvideo", "--enable-decoder=mpeg2video",
                            "--enable-encoder=mpeg2video", "--enable-muxer=mpeg2video"))
