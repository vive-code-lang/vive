from avformat.mov_stereo.build import READ, WRITE, library
from . import Package

package = Package("mov-stereo", "avformat/mov_stereo/ffmpeg.patch", "libavformat/mov", READ, library,
                  ("--enable-demuxer=mov", "--enable-muxer=mov,mp4", "--enable-decoder=h264,hevc"),
                  additional_callers=(("libavformat/movenc", WRITE),))
