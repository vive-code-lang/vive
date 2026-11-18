"""Vulkan per-execution shader descriptors and command bindings."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from avutil.vulkan_registration import source_package

HERE = Path(__file__).resolve().parents[2] / "avutil/vulkan_bind"
ROOTS = tuple("vkbind_" + name for name in ("register", "write", "offset", "images", "constants", "bind"))
SOURCE = HERE / "bindings.vive"
GROUPS = ((SOURCE, ROOTS, (SOURCE,)),)


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for header in ("vive_vkbind.h", "vulkan_bind_adapter.h"):
        copyfile(HERE / header, link / header)
    return archive_exports(link, compiler, runtime, cc, "vive_vkbind.h", "libvive_vkbind.a", GROUPS)


package = source_package("vkbind", "avutil/vulkan_bind/ffmpeg.patch", ROOTS, library)
