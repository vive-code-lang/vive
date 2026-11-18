"""Build the checked Vulkan frame and shader planners."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
DEVICE = ("sws_vk_device", "sws_vk_execute")
GEOMETRY = ("sws_vk_rect", "sws_vk_workgroup")
SHADER = ("sws_vk_shader",)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_swscale_graph_vulkan.h", "vk_device.h", "vk_execute.h", "vk_shader.h", "vk_compile.h", "vk_graph_copy.h"):
        copyfile(HERE / name, out / name)
    device = HERE / "device.vive"
    shader = HERE / "shader.vive"
    return archive_exports(out, native, runtime, cc, "vive_swscale_graph_vulkan.h",
                           "libvive_swscale_graph_vulkan.a",
                           [(device, DEVICE + GEOMETRY, (device,)), (shader, SHADER, (shader,))])
