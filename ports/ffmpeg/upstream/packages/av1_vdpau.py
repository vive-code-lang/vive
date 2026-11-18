"""The VDPAU AV1 decoder's registered picture and tile submissions."""
from av1.vdpau.build import ROOTS, library
from . import Package

CALLER = "libavcodec/vdpau_av1"
package = Package("av1-vdpau", "av1/vdpau/ffmpeg.patch", CALLER, ROOTS, library,
                  native_pkgconfig=(("--enable-vdpau", "vdpau"),), caller_conditions=((CALLER, "CONFIG_AV1_VDPAU_HWACCEL"),))
