from avutil.stereo3d.build import ROOTS, library
from . import Package

package = Package("stereo3d", "avutil/stereo3d/ffmpeg.patch", "libavutil/stereo3d", ROOTS, library,
                  ("--enable-demuxer=mov,hevc", "--enable-decoder=hevc", "--enable-parser=hevc"))
