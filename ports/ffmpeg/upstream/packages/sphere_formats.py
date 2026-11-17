from avformat.spherical.build import MKV, MOV, library
from . import Package

package = Package("sphere-formats", "avformat/spherical/ffmpeg.patch", "libavformat/mov", MOV, library,
                  ("--enable-demuxer=mov,matroska", "--enable-decoder=h264,hevc", "--enable-parser=h264,hevc"),
                  additional_callers=(("libavformat/matroskadec", MKV),))
