"""Vulkan shader specialization, pipeline and sampler lifetime."""
from avutil.vulkan_pipeline.build import ROOTS, library
from . import Package

CALLER = "libavutil/vulkan"
package = Package("vulkan-pipeline", "avutil/vulkan_pipeline/ffmpeg.patch", CALLER, ROOTS, library,
                  caller_conditions=((CALLER, "CONFIG_VULKAN"),))
