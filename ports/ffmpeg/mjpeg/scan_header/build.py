"""Build the JPEG scan-header reader and escaped hardware-slice span."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("mjpeg_sos_read", "mjpeg_sos_raw_extent")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for name in ("mjpeg_sos.h", "sos_adapter.h"):
        shutil.copyfile(HERE / name, link / name)
    source = HERE / "scan.vive"
    return archive_exports(link, compiler, runtime, cc, "mjpeg_sos.h", "libvive_mjpeg_sos.a",
                           ((source, ROOTS, (source,)),))
