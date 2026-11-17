"""Build HEVC transform-unit dispatch and its shared cross-component sample worker."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("hevc_transform_unit", "hevc_transform_scans", "hevc_cross_apply", "hevc_cross_begin", "hevc_coefficient_layout")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    cross = HERE.parent / "hevc_cross"
    for path in (HERE / "vive_hevc_unit.h", HERE / "hevc_unit_adapter.h",
                 cross / "vive_hevc_cross.h"):
        copyfile(path, out / path.name)
    copyfile(cross / "hevc_cross_cabac.h", out / "hevc_unit_cross_cabac.h")
    source = HERE / "unit.vive"
    prediction = cross / "prediction.vive"
    return archive_exports(out, native, runtime, cc, "vive_hevc_unit.h", "libvive_hevc_unit.a",
                           [(source, ROOTS[:2], (source,)), (prediction, ROOTS[2:], (prediction,))])
