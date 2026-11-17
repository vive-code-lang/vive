"""Registered DRM PRIME frame mapping, transfers, and device lifecycle."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avutil/hwcontext_drm"
ROOTS = tuple("drm_" + name for name in (
    "access", "device_create", "device_drop", "buffer", "formats", "release", "transfer", "map_from",
))
CALLER = "libavutil/hwcontext_drm"


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for name in ("vive_hwdrm.h", "drm_adapter.h"):
        copyfile(HERE / name, link / name)
    source = HERE / "drm.vive"
    return archive_exports(link, compiler, runtime, cc, "vive_hwdrm.h", "libvive_hwdrm.a",
                           ((source, ROOTS, (source,)),))


package = Package("hwdrm", "avutil/hwcontext_drm/ffmpeg.patch", CALLER, ROOTS, library, (),
                  caller_conditions=((CALLER, "CONFIG_LIBDRM"),))
