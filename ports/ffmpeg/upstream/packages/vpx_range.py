"""The common arithmetic reader used by FFmpeg's VP5 through VP9 decoders."""
from vpx_range.build import library
from . import Package

SYMBOL = ("vpx_symbol",)
END = ("vpx_end", *SYMBOL)

package = Package("vpx-range", "vpx_range/ffmpeg.patch", "libavcodec/vpx_rac", ("vpx_begin",),
                  library, ("--enable-decoder=vp5,vp6,vp6f,vp6a,vp7,vp8,vp9",
                            "--enable-demuxer=avi,flv,ea,ivf,matroska"),
                  additional_callers=(("libavcodec/vp5", END),
                                      ("libavcodec/vp56", SYMBOL),
                                      ("libavcodec/vp6", END),
                                      ("libavcodec/vp8", END),
                                      ("libavcodec/vp9", END)),
                  caller_features=(("libavcodec/vp8", "!CONFIG_LIBVIVE_VP8_NATIVE_HEADER", ("vpx_normalize",)),
                                   ("libavcodec/vp9block", "!CONFIG_LIBVIVE_VP9_MODES", SYMBOL),
                                   ("libavcodec/vp9block", "!CONFIG_LIBVIVE_VP9_RESIDUAL", SYMBOL),
                                   ("libavcodec/vp9mvs", "!CONFIG_LIBVIVE_VP9_MOTION", SYMBOL),))
