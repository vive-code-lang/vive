"""Public libavutil RefStruct objects and reusable reference-counted pools."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avutil/refstruct"
OBJECTS = ("refstruct_zero", "refstruct_alloc", "refstruct_hold",
           "refstruct_exclusive", "refstruct_unref", "refstruct_replace")
POOL = ("refstruct_open_pool", "refstruct_release_pool", "refstruct_return_entry",
        "refstruct_close_pool", "refstruct_get")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_refstruct.h"
    shutil.copyfile(HERE / header, link / header)
    objects, pool = HERE / "objects.vive", HERE / "pool.vive"
    groups = ((objects, OBJECTS, (objects,)), (pool, POOL + ("refstruct_flags",), (pool,)))
    return archive_exports(link, compiler, runtime, cc, header, "libvive_refstruct.a", groups)


package = Package("refstruct", "avutil/refstruct/ffmpeg.patch", "libavutil/refstruct",
                  OBJECTS + POOL, library, ())
