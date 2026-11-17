from avutil.film_grain.build import ROOTS, library
from . import Package

package = Package("film-grain", "avutil/film_grain/ffmpeg.patch", "libavutil/film_grain_params", ROOTS, library,
                  ("--enable-demuxer=hevc,h264", "--enable-decoder=h264,hevc", "--enable-parser=h264,hevc"))
