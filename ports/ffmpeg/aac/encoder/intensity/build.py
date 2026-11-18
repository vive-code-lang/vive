"""Checked AAC encoder intensity routines."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('aacei_book', 'aacei_search', 'aacei_energy', 'aacei_mix', 'aacei_error')


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for path in (HERE / "intensity_abi.h", HERE / "intensity_adapter.h"):
        shutil.copyfile(path, link / path.name)
    module = HERE / "intensity.vive"
    return archive_exports(link, native, runtime, cc, "intensity_abi.h", "libvive_aac_encoder_intensity.a",
                           [(module, ROOTS, (module,))])
