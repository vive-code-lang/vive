"""Checked AAC encoder quant routines."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('aaceq_wire', 'aaceq_sections')


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for path in (HERE / "quant_abi.h", HERE / "quant_adapter.h"):
        shutil.copyfile(path, link / path.name)
    module = HERE / "quant.vive"
    return archive_exports(link, native, runtime, cc, "quant_abi.h", "libvive_aac_encoder_quant.a",
                           [(module, ROOTS, (module, runtime.parent / "std/ambient_f32.vive"))])
