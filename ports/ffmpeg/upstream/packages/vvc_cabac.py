from h26x.vvc_cabac.build import ROOTS, library
from . import Package

package = Package("vvc-cabac", "h26x/vvc_cabac/ffmpeg.patch", "libavcodec/vvc/cabac", ROOTS, library,
                  native_options=("--enable-decoder=vvc", "--enable-parser=vvc", "--enable-demuxer=vvc",
                                  "--enable-muxer=framecrc"))
