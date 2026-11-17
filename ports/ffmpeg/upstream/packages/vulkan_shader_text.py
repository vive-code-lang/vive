"""GLSL generation, descriptor declarations and stage selection."""
from avutil.vulkan_shader_text.build import ROOTS, library
from . import Package

CALLER = "libavutil/vulkan"
package = Package("vulkan-shader-text", "avutil/vulkan_shader_text/ffmpeg.patch", CALLER, ROOTS, library,
                  caller_conditions=((CALLER, "CONFIG_VULKAN"),))
