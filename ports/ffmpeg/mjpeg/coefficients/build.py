"""Build the checked JPEG DCT coefficient readers for libavcodec."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
VALUES = ("mjpeg_dct_refine_dc",)
READERS = ("mjpeg_dct_dc", "mjpeg_dct_sequential", "mjpeg_dct_initial_dc",
           "mjpeg_dct_first_ac", "mjpeg_dct_refine_ac")
ROOTS = VALUES + READERS


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for name in ("jdct_vive.h", "jdct_adapter.h"):
        shutil.copyfile(HERE / name, link / name)
    blocks = HERE / "block.vive"
    groups = ((HERE / "values.vive", VALUES, ()), (blocks, READERS, (blocks,)))
    return archive_exports(link, compiler, runtime, cc, "jdct_vive.h",
                           "libvive_mjpeg_coefficients.a", groups)
