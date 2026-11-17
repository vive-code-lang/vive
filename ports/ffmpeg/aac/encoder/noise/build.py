"""Checked AAC encoder noise routines."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('aacpn_cutoff', 'aacpn_analyze')


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for path in (HERE / "noise_abi.h", HERE / "noise_adapter.h"):
        shutil.copyfile(path, link / path.name)
    module = HERE / "noise.vive"
    return archive_exports(link, native, runtime, cc, "noise_abi.h", "libvive_aac_encoder_noise.a",
                           [(module, ROOTS, (module, HERE.parent / "bandwidth.vive"))])
