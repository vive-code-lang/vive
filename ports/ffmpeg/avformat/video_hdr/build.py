"""Build MOV and Matroska static HDR metadata readers and writers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MOV = ("mov_hdr_read", "mov_hdr_write")
MKV = ("mkv_hdr_read", "mkv_hdr_write")


def library(out, native, cc, runtime):
    include = out / "video_hdr"
    include.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_video_hdr.h", out / "vive_video_hdr.h")
    for name in ("layout.h", "mov_read.h", "mov_write.h", "mkv_read.h", "mkv_write.h"):
        copyfile(HERE / name, include / name)
    mov, mkv = HERE / "mov.vive", HERE / "matroska.vive"
    return archive_exports(out, native, runtime, cc, "vive_video_hdr.h", "libvive_video_hdr.a",
                           [(mov, MOV, (mov,)), (mkv, MKV, (mkv, runtime.parent / "std/ambient_f64.vive"))])
