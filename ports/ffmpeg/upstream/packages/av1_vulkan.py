"""AV1 reference slots, picture descriptors and tile submission for Vulkan Video."""
from av1.vulkan.build import ROOTS, library
from . import Package

CALLER = "libavcodec/vulkan_av1"
package = Package("av1-vulkan", "av1/vulkan/ffmpeg.patch", CALLER, ROOTS, library,
                  ("--enable-decoder=av1", "--enable-hwaccel=av1_vulkan"),
                  caller_conditions=((CALLER, "CONFIG_AV1_VULKAN_HWACCEL"),))
