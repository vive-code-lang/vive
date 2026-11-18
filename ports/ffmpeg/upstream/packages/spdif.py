from spdif.build import DTS, INPUT, MAT, OUTPUT, SWAP, WIRE, library
from . import Package

package = Package("spdif", "spdif/ffmpeg.patch", "libavformat/spdif", SWAP, library,
                  ("--enable-demuxer=spdif", "--enable-muxer=spdif"),
                  additional_callers=(("libavformat/spdifdec", INPUT + WIRE),
                                      ("libavformat/spdifenc", OUTPUT + MAT + DTS)))
