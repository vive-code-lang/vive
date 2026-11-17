"""Vulkan shader specialization, pipeline and sampler lifetime."""
from avutil.vulkan_pipeline.build import ROOTS, library
from avutil.vulkan_registration import source_package

package = source_package("vulkan-pipeline", "avutil/vulkan_pipeline/ffmpeg.patch", ROOTS, library)
