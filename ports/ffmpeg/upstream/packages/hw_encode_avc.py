"""Portable parameter construction shared by VAAPI, D3D12 and Vulkan H264 encoders."""
from h26x.hw_encode_avc.build import ROOTS, library
from . import Package

CALLER = "libavcodec/hw_base_encode_h264"
package = Package("hw-encode-avc", "h26x/hw_encode_avc/ffmpeg.patch", CALLER, ROOTS, library,
                  ("--enable-encoder=h264_vulkan,h264_vaapi,h264_d3d12va",),
                  caller_conditions=tuple((CALLER, flag) for flag in (
                      "CONFIG_H264_VULKAN_ENCODER", "CONFIG_H264_VAAPI_ENCODER", "CONFIG_H264_D3D12VA_ENCODER")))
