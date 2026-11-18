"""Use the checked macroblock entropy readers in FFmpeg's original VP8 decoder."""
from vp8.native_tokens.build import ROOTS, library
from . import Package

package = Package("vp8-native-tokens", "vp8/native_tokens/ffmpeg.patch",
                  "libavcodec/vp8", ROOTS, library,
                  ("--enable-decoder=vp8", "--enable-demuxer=ivf"))
