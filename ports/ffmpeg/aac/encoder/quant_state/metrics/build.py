"""Build the floating-point metrics shared by FFmpeg's AAC encoder tools."""
from pathlib import Path
from shutil import copyfile

HERE = Path(__file__).resolve().parent
ENC = HERE.parent.parent
SCALARS = tuple("aac_qmetric_" + name for name in
                ("pow34", "quant", "book", "maxsf", "nearest", "bmax", "lcg"))
WINDOWS = ("aac_qmetric_peak", "aac_qmetric_form", "aac_qmetric_minsf")
ROOTS = SCALARS + WINDOWS


def groups():
    scalar = HERE / "scalar.vive"
    window = HERE / "windows.vive"
    return [(scalar, SCALARS, (scalar,)),
            (window, WINDOWS, (ENC / "twoloop/thresholds.vive", ENC / "psy/math.vive"))]


def install(out):
    for name in ("vive_aac_quant_metrics.h", "aac_quant_metrics_adapter.h",
                 "aac_quant_lcg_adapter.h"):
        copyfile(HERE / name, out / name)
