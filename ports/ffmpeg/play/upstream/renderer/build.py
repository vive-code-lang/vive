"""Build FFplay's optional libplacebo/Vulkan renderer and its availability path."""
from pathlib import Path
from play.upstream.archive import player_archive

HERE = Path(__file__).resolve().parent
ROOTS = ("play_vk_factory",)
VULKAN_ROOTS = ("play_vk_create", "play_vk_destroy", "play_vk_display", "play_vk_resize", "play_vk_numeric_option")


def library(link, compiler, cc, runtime):
    device, frames = HERE / "device.vive", HERE / "frames.vive"
    groups = ((device, (*ROOTS, "play_vk_create", "play_vk_destroy"), (device,)),
              (device, ("play_vk_numeric_option",), ()),
              (frames, ("play_vk_display", "play_vk_resize"),
               (frames, runtime.parent / "std/ambient_f32.vive", runtime.parent / "std/ambient_f64.vive")))
    return player_archive(HERE, link, compiler, cc, runtime, "renderer", groups)
