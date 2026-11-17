"""Build SMV's shared-JPEG frame scheduling for libavcodec."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("mjpeg_smv_receive",)


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for name in ("mjpeg_smv.h", "smv_adapter.h"):
        shutil.copyfile(HERE / name, link / name)
    source = HERE / "frames.vive"
    return archive_exports(link, compiler, runtime, cc, "mjpeg_smv.h", "libvive_mjpeg_smv.a",
                           ((source, (*ROOTS, "mjpeg_smv_crop"), (source,)),))
