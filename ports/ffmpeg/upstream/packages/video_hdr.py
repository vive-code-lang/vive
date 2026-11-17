from avformat.video_hdr.build import MKV, MOV, library
from . import Package

package = Package("video-hdr", "avformat/video_hdr/ffmpeg.patch", "libavformat/mov", MOV[:1], library,
                  ("--enable-demuxer=mov,matroska", "--enable-muxer=mov,mp4,matroska", "--enable-decoder=hevc"),
                  additional_callers=(("libavformat/movenc", MOV[1:]), ("libavformat/matroskadec", MKV[:1]),
                                      ("libavformat/matroskaenc", MKV[1:])))
