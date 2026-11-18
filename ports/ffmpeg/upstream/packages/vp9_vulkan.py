from vp9.vulkan.build import ROOTS, library
from . import Package

CALLER = 'libavcodec/vulkan_vp9'
package = Package('vp9-vulkan', 'vp9/vulkan/ffmpeg.patch', CALLER, ROOTS, library,
                  ('--enable-decoder=vp9', '--enable-hwaccel=vp9_vulkan'),
                  caller_conditions=((CALLER, 'CONFIG_VP9_VULKAN_HWACCEL'),))
