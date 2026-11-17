"""Register the four FFmpeg libraries which compile the shared vulkan.c source."""
from upstream.packages import Package

UTILITY = "libavutil/vulkan"
CODEC = "libavcodec/vulkan"
FILTER = "libavfilter/vulkan"
SCALE = "libswscale/vulkan/vulkan"
FILTER_GRAPH = tuple("CONFIG_" + name.upper() + "_FILTER" for name in (
    "avgblur_vulkan", "blend_vulkan", "bwdif_vulkan", "chromaber_vulkan", "gblur_vulkan",
    "interlace_vulkan", "libplacebo", "nlmeans_vulkan", "overlay_vulkan", "scale_vulkan",
    "transpose_vulkan", "xfade_vulkan", "color_vulkan",
))


def source_package(feature, patch, roots, library, *, callers=(), conditions=()):
    return Package(feature, patch, UTILITY, roots, library,
                   additional_callers=tuple((name, roots) for name in (CODEC, FILTER, SCALE)) + callers,
                   caller_conditions=((UTILITY, "CONFIG_VULKAN"),
                                      (CODEC, ("CONFIG_VULKAN", "CONFIG_AVCODEC")),
                                      (SCALE, ("CONFIG_VULKAN", "CONFIG_SWSCALE")),
                                      *((FILTER, f) for f in (*FILTER_GRAPH, "CONFIG_HFLIP_VULKAN_FILTER",
                                                                "CONFIG_VFLIP_VULKAN_FILTER")),
                                      *conditions))
