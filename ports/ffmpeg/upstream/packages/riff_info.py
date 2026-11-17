from riff.info.build import READ, WRITE, library
from . import Package


package = Package("riff-info", "riff/info/ffmpeg.patch", "libavformat/riffdec", READ, library,
                  ("--enable-demuxer=wav,avi", "--enable-muxer=wav,avi"),
                  additional_callers=(("libavformat/riffenc", WRITE),))
