"""FFmpeg allocation, resizing, dynamic arrays and ownership-on-failure."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avutil/memory"
ROOTS = tuple("avmem_" + name for name in (
    "fill", "copy", "product", "allocate", "zeroed", "array", "drop_slot", "resize_slot",
    "resize_array_slot", "clone", "fast", "append",
))


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_avmemory.h"
    shutil.copyfile(HERE / header, link / header)
    source = HERE / "allocation.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_avmemory.a",
                           ((source, ROOTS, (source,)),))


package = Package("avmemory", "avutil/memory/ffmpeg.patch", "libavutil/mem", ROOTS, library, ())
