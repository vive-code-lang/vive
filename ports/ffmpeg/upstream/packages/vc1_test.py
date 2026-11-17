from avformat.vc1_test.build import FLAGS, READ, WRITE, library
from . import Package


package = Package("vc1-test", "avformat/vc1_test/ffmpeg.patch", "libavformat/vc1test", READ, library, FLAGS,
                  additional_callers=(("libavformat/vc1testenc", WRITE),),
                  caller_conditions=(("libavformat/vc1test", "CONFIG_VC1T_DEMUXER"),
                                     ("libavformat/vc1testenc", "CONFIG_VC1T_MUXER")))
