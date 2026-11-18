from riff.codec.build import READ, WRITE, library
from . import Package


package = Package("riff-codec", "riff/codec/ffmpeg.patch", "libavformat/riffdec", READ, library,
                  additional_callers=(("libavformat/riffenc", WRITE),))
