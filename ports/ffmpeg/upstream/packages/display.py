from avutil.display.build import ROOTS, library
from . import Package

package = Package("display", "avutil/display/ffmpeg.patch", "libavutil/display", ROOTS, library,
                  ("--enable-demuxer=mov", "--enable-decoder=h264", "--enable-parser=h264"))
