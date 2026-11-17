"""Staged Vulkan command and capability discovery across FFmpeg."""
from avutil.vulkan_loader.build import ROOTS, library
from avutil.vulkan_registration import FILTER_GRAPH, source_package

HW = "libavutil/hwcontext_vulkan"
FILTER = "libavfilter/vulkan_filter"
DECODE = "libavcodec/vulkan_decode"
ENCODE = "libavcodec/vulkan_encode"
DECODERS = ("av1", "dpx", "ffv1", "h264", "hevc", "vp9", "prores_raw", "prores")
ENCODERS = ("av1", "h264", "hevc")
package = source_package("vulkan-loader", "avutil/vulkan_loader/ffmpeg.patch", ROOTS, library,
                         callers=((HW, ("vkl_load",)), (FILTER, ROOTS), (DECODE, ROOTS), (ENCODE, ROOTS)),
                         conditions=((HW, "CONFIG_VULKAN"), *((FILTER, f) for f in FILTER_GRAPH),
                                     *((DECODE, "CONFIG_" + n.upper() + "_VULKAN_HWACCEL") for n in DECODERS),
                                     *((ENCODE, "CONFIG_" + n.upper() + "_VULKAN_ENCODER") for n in ENCODERS)))
