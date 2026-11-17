from vp9.config.build import RECORD, ROOTS, library
from . import Package

package = Package("vpcc", "vp9/config/ffmpeg.patch", "libavformat/vpcc", ROOTS, library,
                  ("--enable-decoder=vp9", "--enable-parser=vp9", "--enable-demuxer=ivf,matroska", "--enable-muxer=mp4"),
                  additional_callers=(("libavcodec/videotoolbox_vp9", RECORD),),
                  caller_conditions=(("libavcodec/videotoolbox_vp9", "CONFIG_VP9_VIDEOTOOLBOX_HWACCEL"),))
