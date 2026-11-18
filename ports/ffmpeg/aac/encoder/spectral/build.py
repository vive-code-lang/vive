"""Checked AAC encoder spectral routines."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('aacs_geometry', 'aacs_zero', 'aacs_spectral')


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for path in (HERE / "spectral_abi.h", HERE / "spectral_adapter.h"):
        shutil.copyfile(path, link / path.name)
    module = HERE / "spectral.vive"
    return archive_exports(link, native, runtime, cc, "spectral_abi.h", "libvive_aac_encoder_spectral.a",
                           [(module, ROOTS, (module, HERE.parent / "quant_state/metrics/scalar.vive"))])
