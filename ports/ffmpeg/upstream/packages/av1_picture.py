"""Registered AV1 temporal-unit parser and decoder picture metadata."""
from av1.build import library
from . import Package


package = Package("av1-picture", "av1/ffmpeg.patch", "libavcodec/av1_parser", ("av1_parser_read",),
                  library, ("--enable-parser=av1", "--enable-decoder=av1",
                            "--enable-demuxer=av1,obu,ivf"),
                  additional_callers=(("libavcodec/av1_parse", ("av1_frame_rate", "av1_split_packet")),
                                      ("libavcodec/av1dec", ("av1_decode_format",))))
