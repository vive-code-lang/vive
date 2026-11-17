from rkmpp.decode.build import ROOTS, library
from . import Package

CALLER = "libavcodec/rkmppdec"
CODECS = ("h264", "hevc", "vp8", "vp9")
package = Package("rkmpp-decode", "rkmpp/decode/ffmpeg.patch", CALLER, ROOTS, library,
                  ("--enable-decoder=" + ",".join(name + "_rkmpp" for name in CODECS),),
                  caller_conditions=tuple((CALLER, "CONFIG_" + codec.upper() + "_RKMPP_DECODER") for codec in CODECS),
                  native_pkgconfig=(("--enable-libdrm", "libdrm"), ("--enable-rkmpp", "rockchip_mpp >= 1.3.8")))
