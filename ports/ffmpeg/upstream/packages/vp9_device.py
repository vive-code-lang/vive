from vp9.device.build import PICTURE, NVDEC, VAAPI, VDPAU, library
from . import Package

NV, VA, VDP = ("libavcodec/" + name + "_vp9" for name in ("nvdec", "vaapi", "vdpau"))
package = Package("vp9-device", "vp9/device/ffmpeg.patch", NV, PICTURE + NVDEC, library,
                  ("--enable-decoder=vp9", "--enable-hwaccel=vp9_nvdec,vp9_vaapi,vp9_vdpau"),
                  additional_callers=((VA, PICTURE + VAAPI), (VDP, PICTURE + VDPAU)),
                  caller_conditions=((NV, "CONFIG_VP9_NVDEC_HWACCEL"), (VA, "CONFIG_VP9_VAAPI_HWACCEL"),
                                     (VDP, "CONFIG_VP9_VDPAU_HWACCEL")),
                  native_pkgconfig=(("--enable-ffnvcodec", "ffnvcodec"), ("--enable-nvdec", "ffnvcodec"),
                                    ("--enable-vaapi", "libva-drm"), ("--enable-vdpau", "vdpau")))
