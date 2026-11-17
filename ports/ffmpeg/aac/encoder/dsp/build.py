"""Checked AAC encoder dsp routines."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('aacd_power', 'aacd_quantize')


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for path in (HERE / "encoder_dsp_abi.h", HERE / "encoder_dsp_adapter.h"):
        shutil.copyfile(path, link / path.name)
    module = HERE / "dsp.vive"
    return archive_exports(link, native, runtime, cc, "encoder_dsp_abi.h", "libvive_aac_encoder_dsp.a",
                           [(module, ROOTS, (module,))])
