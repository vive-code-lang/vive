from rkmpp.encode.build import ROOTS, library
from . import Package

CALLER = "libavcodec/rkmppenc"
CODECS = ("h264", "hevc")
package = Package("rkmpp-encode", "rkmpp/encode/ffmpeg.patch", CALLER, ROOTS, library,
                  ("--enable-encoder=" + ",".join(name + "_rkmpp" for name in CODECS),),
                  caller_conditions=tuple((CALLER, "CONFIG_" + codec.upper() + "_RKMPP_ENCODER") for codec in CODECS),
                  native_pkgconfig=(("--enable-libdrm", "libdrm"), ("--enable-rkmpp", "rockchip_mpp >= 1.3.8")))
