"""GLSL generation, descriptor declarations and stage selection."""
from avutil.vulkan_shader_text.build import ROOTS, library
from avutil.vulkan_registration import source_package

package = source_package("vulkan-shader-text", "avutil/vulkan_shader_text/ffmpeg.patch", ROOTS, library)
