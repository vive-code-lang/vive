"""The registered AV1 decoder's VAAPI picture, reference and tile callbacks."""
from av1.vaapi.build import ROOTS, library
from . import Package

CALLER = "libavcodec/vaapi_av1"
package = Package("av1-vaapi", "av1/vaapi/ffmpeg.patch", CALLER, ROOTS, library,
                  ("--enable-decoder=av1", "--enable-hwaccel=av1_vaapi"),
                  caller_conditions=((CALLER, "CONFIG_AV1_VAAPI_HWACCEL"),),
                  native_pkgconfig=(("--enable-vaapi", "libva-drm"),))
