from h26x.vvc_scaled_filters.build import ROOTS, library
from . import Package

package = Package("vvc-scaled-filters", "h26x/vvc_scaled_filters/ffmpeg.patch", "libavcodec/vvc/dsp", ROOTS, library,
                  native_patches=("native-weighted-scaled.patch",),
                  native_options=("--enable-decoder=vvc", "--enable-parser=vvc", "--enable-demuxer=vvc",
                                  "--enable-muxer=framecrc,framemd5"))
