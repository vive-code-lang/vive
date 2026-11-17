from avformat.matroska_stereo.build import READ, WRITE, library
from . import Package

package = Package("mkv-stereo", "avformat/matroska_stereo/ffmpeg.patch", "libavformat/matroskadec", READ, library,
                  ("--enable-muxer=matroska,webm", "--enable-demuxer=matroska,ogg", "--enable-decoder=theora,h264"),
                  additional_callers=(("libavformat/matroskaenc", WRITE),))
