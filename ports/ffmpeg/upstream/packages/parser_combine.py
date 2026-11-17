"""Frame assembly shared by registered elementary-stream parsers."""
from parser_combine.build import ROOTS, library
from . import Package


package = Package("parser-combine", "parser_combine/ffmpeg.patch", "libavcodec/parser", ROOTS,
                  library, ("--enable-parser=h264,dnxhd", "--enable-decoder=h264,dnxhd",
                            "--enable-encoder=dnxhd", "--enable-muxer=dnxhd"))
