from h26x.hw_avc_refs.build import ROOTS, library
from . import Package

VULKAN = "libavcodec/vulkan_encode_h264"
VAAPI = "libavcodec/vaapi_encode_h264"

package = Package("hw-avc-refs", "h26x/hw_avc_refs/ffmpeg.patch", VULKAN, ROOTS, library,
                  ("--enable-encoder=h264_vulkan,h264_vaapi",), additional_callers=((VAAPI, ROOTS),),
                  caller_conditions=((VULKAN, "CONFIG_H264_VULKAN_ENCODER"),
                                     (VAAPI, "CONFIG_H264_VAAPI_ENCODER")))
