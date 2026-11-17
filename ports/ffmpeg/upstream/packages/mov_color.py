from avformat.mov_color.build import READ, WRITE, library
from . import Package

package = Package("mov-color", "avformat/mov_color/ffmpeg.patch", "libavformat/mov", READ, library,
                  ("--enable-demuxer=mov", "--enable-muxer=mov,mp4,avif", "--enable-decoder=h264,hevc,av1"),
                  additional_callers=(("libavformat/movenc", WRITE),))
