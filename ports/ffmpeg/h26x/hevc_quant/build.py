"""Build the HEVC CABAC residual inverse-quantization workers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("hevc_quant_plan", "hevc_quant_scatter")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_hevc_quant.h"
    for name in (header, "hevc_quant_adapter.h"):
        copyfile(HERE / name, out / name)
    return archive_exports(out, native, runtime, cc, header, "libvive_hevc_quant.a",
                           [(HERE / "quant.vive", ROOTS, ())])
