from caf.build import INPUT, METADATA, OUTPUT, PACKETS, library
from . import Package


package = Package("caf", "caf/ffmpeg.patch", "libavformat/cafdec", INPUT + METADATA + PACKETS, library,
                  ("--enable-demuxer=caf", "--enable-muxer=caf"),
                  additional_callers=(("libavformat/cafenc", OUTPUT),),
                  caller_conditions=(("libavformat/cafdec", "CONFIG_CAF_DEMUXER"),
                                     ("libavformat/cafenc", "CONFIG_CAF_MUXER")))
