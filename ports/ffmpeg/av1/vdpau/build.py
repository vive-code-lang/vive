"""Build AV1 VDPAU picture submission and its native layout conversions."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
JOBS = ("av1_vdp_begin", "av1_vdp_slice", "av1_vdp_open", "av1_vdp_end")
ARRAYS = ("av1_vdp_extents", "av1_vdp_cdef", "av1_vdp_grain_plane")
MASK = ("av1_vdp_segments",)
ROOTS = (*JOBS, *ARRAYS, *MASK)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for path in HERE.glob("*.h"):
        copyfile(path, out / path.name)
    driver = HERE / "driver.vive"
    arrays, fields = HERE.parent / "hardware_arrays.vive", HERE.parent / "hardware_fields.vive"
    procedures = {name: name.replace("_vdp_", "_hw_") for name in ARRAYS}
    procedures[MASK[0]] = "av1_hw_feature_masks"
    return archive_exports(out, compiler, runtime, cc, "av1_vdp_api.h", "libvive_av1_vdpau.a",
                           ((driver, JOBS, (driver,)), (arrays, ARRAYS, ()), (fields, MASK, ())),
                           procedures=procedures, generated_header=True)
