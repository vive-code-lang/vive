"""Build the HEVC range-extension cross-component prediction workers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("hevc_cross_apply", "hevc_cross_begin", "hevc_coefficient_layout")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_hevc_cross.h"
    for name in (header, "hevc_cross_adapter.h", "hevc_cross_cabac.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "prediction.vive"
    return archive_exports(out, native, runtime, cc, header, "libvive_hevc_cross.a",
                           [(source, ROOTS, (source,))])
