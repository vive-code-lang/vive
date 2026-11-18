"""Hardware-frame format negotiation and allocation for the Vulkan device."""
from avutil.hwcontext_vulkan.build import CUDA_ROOTS, DRM_ROOTS, ROOTS, VAAPI_ROOT, library
from . import Package

CALLER = "libavutil/hwcontext_vulkan"
package = Package("hwcontext-vulkan", "avutil/hwcontext_vulkan/ffmpeg.patch", CALLER, ROOTS, library,
                  native_pkgconfig=(("--enable-vulkan", "vulkan >= 1.3.277"),),
                  caller_conditions=((CALLER, "CONFIG_VULKAN"),),
                  configured_roots=tuple(("CONFIG_LIBDRM", r) for r in DRM_ROOTS) +
                                   ((("CONFIG_LIBDRM", "CONFIG_VAAPI"), VAAPI_ROOT),) +
                                   tuple(("CONFIG_CUDA", r) for r in CUDA_ROOTS))
