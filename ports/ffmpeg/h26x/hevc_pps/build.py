"""Install the HEVC picture parameter set reader in libavcodec."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("hevc_pps_read", "hevc_pps_close")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_hevc_pps.h", "pps_adapter.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "bit_context.h", out / "bit_context.h")
    groups = [(source, (name,), (source,)) for source, name in
              zip((HERE / "pps.vive", HERE / "close.vive"), ROOTS)]
    return archive_exports(out, native, runtime, cc, "vive_hevc_pps.h", "libvive_hevc_pps.a", groups)
