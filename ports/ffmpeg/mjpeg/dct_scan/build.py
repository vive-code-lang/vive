"""Build sequential and progressive MJPEG scan drivers for libavcodec."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
SCAN = ("mjpeg_dct_scan",)
BLOCK = ("mjpeg_dct_restart_tick", "mjpeg_dct_shift_block", "mjpeg_dct_reference_block")
AC = ("mjpeg_scan_progressive_ac", "mjpeg_scan_progressive_idct")
ROOTS = SCAN + BLOCK + AC


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for name in ("mjpeg_dct_scan.h", "jpeg_restart.h", "dct_scan_adapter.h",
                 "ac/ac_vive.h", "ac/ac_adapter.h"):
        shutil.copyfile(HERE / name, link / Path(name).name)
    scan, ac = HERE / "scan.vive", HERE / "ac/scan.vive"
    groups = ((HERE / "block.vive", BLOCK, ()), (scan, SCAN, (scan,)), (ac, AC, (ac,)))
    return archive_exports(link, compiler, runtime, cc, "mjpeg_dct_scan.h",
                           "libvive_mjpeg_dct_scan.a", groups)
