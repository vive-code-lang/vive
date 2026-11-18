"""Portable parameter construction shared by VAAPI, D3D12 and Vulkan HEVC encoders."""
from h26x.hw_encode_hevc.build import ROOTS, library
from . import Package

CALLER = "libavcodec/hw_base_encode_h265"
package = Package("hw-encode-hevc", "h26x/hw_encode_hevc/ffmpeg.patch", CALLER, ROOTS, library,
                  ("--enable-encoder=hevc_vulkan,hevc_vaapi,hevc_d3d12va",),
                  caller_conditions=tuple((CALLER, flag) for flag in (
                      "CONFIG_HEVC_VULKAN_ENCODER", "CONFIG_HEVC_VAAPI_ENCODER", "CONFIG_HEVC_D3D12VA_ENCODER")))
