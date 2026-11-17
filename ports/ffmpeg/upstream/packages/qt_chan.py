from mov.chan.build import READ, WRITE, library
from . import Package


package = Package("qt-chan", "mov/chan/ffmpeg.patch", "libavformat/mov_chan", READ, library,
                  ("--enable-demuxer=mov,aiff,caf", "--enable-muxer=mov,aiff,caf"),
                  additional_callers=(("libavformat/isom", WRITE),))
