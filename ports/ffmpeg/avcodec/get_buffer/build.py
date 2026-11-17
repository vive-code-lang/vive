"""Build the checked codec frame-pool allocation and stride workers."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("gb_get", "gb_dispose", "gb_width")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "vive_get_buffer.h", link / "vive_get_buffer.h")
    pools, frame = HERE / "pools.vive", HERE / "frame.vive"
    return archive_exports(link, compiler, runtime, cc, "vive_get_buffer.h", "libvive_get_buffer.a",
                           [(frame, ("gb_get",), (frame, pools)), (pools, ("gb_dispose", "gb_width"), (pools,))])
