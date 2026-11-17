from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports

VAAPI = ("vp9_va_quantizers", "vp9_va_geometry", "vp9_va_sequence", "vp9_va_encode_picture")
QSV_SETUP = "vp9_qsv_setup"
QSV_READBACK = "vp9_qsv_readback"
QSV_COMMON = ("qsv_initial_extensions", "qsv_encoded_picture")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for path in HERE.glob("*.h"):
        copyfile(path, out / path.name)
    std = HERE.parents[3] / "core/std"
    trust = (HERE / "vaapi.vive", std / "ambient_f32.vive", std / "ambient_f64.vive")
    return archive_exports(out, compiler, runtime, cc, "vp9_encode_device.h", "libvive_vp9_encode_device.a",
                           [(HERE / "vaapi.vive", VAAPI, trust),
                            (HERE / "qsv.vive", (QSV_SETUP, QSV_READBACK), (HERE / "qsv.vive",)),
                            (HERE.parents[1] / "qsv/encoder.vive", QSV_COMMON, ())])
