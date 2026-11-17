"""Vulkan capability queries, queue family selection and reference ownership."""
from avutil.vulkan_context.build import ROOTS, library
from . import Package

CALLER = "libavutil/vulkan"
package = Package("vulkan-context", "avutil/vulkan_context/ffmpeg.patch", CALLER, ROOTS, library,
                  caller_conditions=((CALLER, "CONFIG_VULKAN"),))
