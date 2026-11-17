"""Real shared TAK checksum and frame/stream-header workers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("tak_streaminfo", "tak_frame_header", "tak_crc")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("tak_adapter.h", "tak_common.h"):
        copyfile(HERE / header, out / header)
    checksum = HERE / "checksum.vive"
    return archive_exports(out, compiler, runtime, cc, "tak_common.h", "libvive_tak_common.a",
                           ((HERE/"header.vive", ROOTS[:2], ()), (checksum, ROOTS[2:], (checksum,))))
