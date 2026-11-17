from avutil.spherical.build import ROOTS, library
from . import Package

package = Package("spherical", "avutil/spherical/ffmpeg.patch", "libavutil/spherical", ROOTS, library,
                  ("--enable-demuxer=mov,matroska", "--enable-decoder=h264", "--enable-parser=h264"))
