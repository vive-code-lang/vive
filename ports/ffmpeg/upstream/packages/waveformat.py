from waveformat.build import READ, WRITE, library
from . import Package


package = Package("waveformat", "waveformat/ffmpeg.patch", "libavformat/riffdec", READ, library,
                  ("--enable-demuxer=wav,w64,avi,asf,matroska,mov", "--enable-muxer=wav,w64,avi,asf,matroska,mov"),
                  additional_callers=(("libavformat/riffenc", WRITE),))
