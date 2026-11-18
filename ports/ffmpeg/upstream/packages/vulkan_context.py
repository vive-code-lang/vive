"""Vulkan capability queries, queue family selection and reference ownership."""
from avutil.vulkan_context.build import ROOTS, library
from avutil.vulkan_registration import source_package

package = source_package("vulkan-context", "avutil/vulkan_context/ffmpeg.patch", ROOTS, library)
