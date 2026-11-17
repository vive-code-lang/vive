from avformat.spherical_mux.build import MKV, MOV, library
from . import Package

package = Package("sphere-mux", "avformat/spherical_mux/ffmpeg.patch", "libavformat/movenc", MOV, library,
                  ("--enable-muxer=mov,mp4,matroska", "--enable-demuxer=mov,matroska"),
                  additional_callers=(("libavformat/matroskaenc", MKV),))
