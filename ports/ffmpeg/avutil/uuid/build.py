"""Build the UUID codec used by libavutil, MXF and IMF."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("ff_uuid_decode", "ff_uuid_encode")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_uuid.h", "uuid_adapter.h"):
        copyfile(HERE / header, out / header)
    copyfile(HERE.parent / "overlap_view.h", out / "vive_ff_overlap_view.h")
    return archive_exports(out, compiler, runtime, cc, "vive_uuid.h", "libvive_uuid.a",
                           [(HERE / "uuid.vive", ROOTS, ())])
