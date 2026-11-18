"""Vulkan execution pools, recorded dependencies and queue submission."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from avutil.vulkan_registration import source_package

HERE = Path(__file__).resolve().parents[2] / "avutil/vulkan_exec"
POOL = tuple("vkpool_" + name for name in ("close", "open", "get", "flags", "query"))
WORK = tuple("vkexec_" + name for name in (
    "wait", "start", "discard", "buffers", "softframe", "destroy_temp", "wait_sem",
    "binary", "frame", "update", "mirror", "submit",
))
ROOTS = POOL + WORK
GROUPS = tuple((HERE / name, roots, (HERE / name,)) for name, roots in (("pool.vive", POOL), ("work.vive", WORK)))


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for header in ("vive_vkexec.h", "vulkan_exec_adapter.h"):
        copyfile(HERE / header, link / header)
    return archive_exports(link, compiler, runtime, cc, "vive_vkexec.h", "libvive_vkexec.a", GROUPS)


package = source_package("vkexec", "avutil/vulkan_exec/ffmpeg.patch", ROOTS, library)
