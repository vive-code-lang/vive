"""Build the parameter and ICC color boxes in MOV, MP4 and HEIF."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
READ = ("mov_color_read",)
WRITE = ("mov_color_select", "mov_color_write")


def library(out, native, cc, runtime):
    include = out / "mov_color"
    include.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_mov_color.h", out / "vive_mov_color.h")
    for name in ("read.h", "write.h"):
        copyfile(HERE / name, include / name)
    read, write = HERE / "read.vive", HERE / "write.vive"
    return archive_exports(out, native, runtime, cc, "vive_mov_color.h", "libvive_mov_color.a",
                           [(read, READ, (read,)), (write, WRITE, (write,))])
