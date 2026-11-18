"""The external GLSL compiler implementation shared by avfilter and swscale."""
from avutil.vulkan_spirv.build import GLSLANG, SHADERC, library
from . import Package

DRIVERS = tuple((f"{directory}/vulkan_{sdk}", roots, flag)
                for directory, library_flag in (("libavfilter", "CONFIG_AVFILTER"),
                                                 ("libswscale/vulkan", "CONFIG_SWSCALE"))
                for sdk, roots, flag in (("shaderc", SHADERC, (library_flag, "CONFIG_LIBSHADERC")),
                                         ("glslang", GLSLANG, (library_flag, "CONFIG_LIBGLSLANG"))))
SC, SC_ROOTS, _ = DRIVERS[0]
package = Package("vulkan-spirv", "avutil/vulkan_spirv/ffmpeg.patch", SC, SC_ROOTS, library,
                  additional_callers=tuple((name, roots) for name, roots, _ in DRIVERS[1:]),
                  caller_conditions=tuple((name, flags) for name, _, flags in DRIVERS))
