from mov.chan.build import ATOM, CHOOSE, READ, WRITE, library
from . import Package


package = Package("qt-chan", "mov/chan/ffmpeg.patch", "libavformat/mov_chan", (READ, CHOOSE), library,
                  ("--enable-demuxer=mov,aiff,caf", "--enable-muxer=mov,aiff,caf"),
                  additional_callers=(("libavformat/isom", (WRITE,)), ("libavformat/movenc", (ATOM,))))
