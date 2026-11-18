"""Registered libavutil Vulkan buffer allocation, mapping, pooling and host import."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from avutil.vulkan_registration import source_package

HERE = Path(__file__).resolve().parents[2] / "avutil/vulkan_buffer"
WORK = tuple("vkbuf_" + name for name in (
    "allocate", "create", "mappings", "flush_one", "release_buf", "dispose", "new_ref", "pooled", "host_map",
))
ROOTS = ("vkbuf_select", *WORK)
SOURCE = HERE / "buffer.vive"
GROUPS = ((HERE / "select.vive", ("vkbuf_select",), ()), (SOURCE, WORK, (SOURCE,)))


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for name in ("vive_vkbuffer.h", "vulkan_buffer_adapter.h"):
        copyfile(HERE / name, link / name)
    return archive_exports(link, compiler, runtime, cc, "vive_vkbuffer.h", "libvive_vkbuffer.a", GROUPS)


package = source_package("vkbuffer", "avutil/vulkan_buffer/ffmpeg.patch", ROOTS, library)
