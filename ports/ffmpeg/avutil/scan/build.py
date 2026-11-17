"""Build the checked format, integer and floating conversion workers for av_sscanf."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports, embed_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("ff_av_scan", "ff_scan_integer", "ff_scan_float")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_scan.h", "scan_adapter.h", "numeric_libm.h"):
        copyfile(HERE / header, out / header)
    std = HERE.parents[3] / "core/std"
    driver, fmt, common = (HERE / name for name in ("driver.vive", "format.vive", "common.vive"))
    policy = HERE / "driver_policy.vive"
    embed_exports(out / "scan_adapter.h", compiler, runtime, "VIVE_SCAN_POLICY", "vive_scan.h",
                  [(policy, ("ff_scan_signed_zero", "ff_scan_decimal_limit"), (policy,))])
    return archive_exports(out, compiler, runtime, cc, "vive_scan.h", "libvive_scanf.a", [
        (driver, ("ff_av_scan",), (driver, fmt, std / "ambient_f32.vive")),
        (fmt, ("ff_scan_space",), (fmt,)),
        (HERE / "integer.vive", ("ff_scan_integer",), (common, std / "ambient_f64.vive")),
        (HERE / "float.vive", ("ff_scan_float",), (common, std / "ambient_f64.vive")),
    ], flags=("-fno-math-errno",))
