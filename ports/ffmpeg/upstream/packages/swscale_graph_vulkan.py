from swscale.graph_vulkan.build import DEVICE, GEOMETRY, SHADER, library
from . import Package

package = Package(feature="swscale-graph-vulkan", patch="swscale/graph_vulkan/ffmpeg.patch",
                  caller="libswscale/vulkan/ops", roots=DEVICE, library=library,
                  caller_conditions=(("libswscale/vulkan/ops", "CONFIG_VULKAN"),),
                  configured_roots=tuple((flag, root) for flag in ("CONFIG_LIBGLSLANG", "CONFIG_LIBSHADERC")
                                         for root in GEOMETRY + SHADER))
