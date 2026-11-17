"""Build the stereoscopic metadata reader and writers at the registered MOV callbacks."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
READ = ("mov_stereo_read",)
WRITE = ("mov_stereo_write_st3d", "mov_stereo_write_fov", "mov_stereo_write_vexu")


def library(out, native, cc, runtime):
    include = out / "mov_stereo"
    include.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_mov_stereo.h", out / "vive_mov_stereo.h")
    for filename in ("read.h", "write.h"):
        copyfile(HERE / filename, include / filename)
    read, write = HERE / "read.vive", HERE / "write.vive"
    return archive_exports(out, native, runtime, cc, "vive_mov_stereo.h", "libvive_mov_stereo.a",
                           [(read, READ, (read,)), (write, WRITE, (write,))])
