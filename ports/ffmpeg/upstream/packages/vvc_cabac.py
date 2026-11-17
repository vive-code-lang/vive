from h26x.vvc_cabac.build import ROOTS, library
from . import Package

NATIVE_PREDICTION = ("CONFIG_LIBVIVE_VVC_CABAC", "!CONFIG_LIBVIVE_VVC_CABAC_PREDICTION")
NATIVE_RESIDUAL = ("CONFIG_LIBVIVE_VVC_CABAC", "CONFIG_LIBVIVE_VVC_CABAC_PREDICTION",
                   "!CONFIG_LIBVIVE_VVC_CABAC_RESIDUAL")

package = Package("vvc-cabac", "h26x/vvc_cabac/ffmpeg.patch", "libavcodec/vvc/cabac", ROOTS, library,
                  configured_roots=(
                      *((NATIVE_PREDICTION, root) for root in ("vcb_inc", "vcb_stream_bits", "vcb_stream_egk", "vcb_stream_limited", "vcb_truncated",)),
                      (NATIVE_RESIDUAL, "vcb_stream_limited"),
                  ),
                  native_options=("--enable-decoder=vvc", "--enable-parser=vvc", "--enable-demuxer=vvc",
                                  "--enable-muxer=framecrc"))
