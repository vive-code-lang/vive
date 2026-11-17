"""Checked AAC encoder lifecycle routines."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('aacr_average', 'aacr_dsp', 'aacr_buffers', 'aacr_release')


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for path in (HERE / "lifecycle_abi.h", HERE / "lifecycle_adapter.h"):
        shutil.copyfile(path, link / path.name)
    module = HERE / "lifecycle.vive"
    return archive_exports(link, native, runtime, cc, "lifecycle_abi.h", "libvive_aac_encoder_lifecycle.a",
                           [(module, ROOTS, (module,))])
