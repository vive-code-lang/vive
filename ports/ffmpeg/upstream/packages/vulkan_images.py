"""Vulkan format representations, image-view ownership and barriers."""
from avutil.vulkan_images.build import ROOTS, library
from . import Package

CALLER = "libavutil/vulkan"
package = Package("vulkan-images", "avutil/vulkan_images/ffmpeg.patch", CALLER, ROOTS, library,
                  caller_conditions=((CALLER, "CONFIG_VULKAN"),))
