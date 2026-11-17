"""Checked AAC encoder stereo routines."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('aacms_pair', 'aacms_peak', 'aacms_search', 'aacms_apply')


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for path in (HERE / "stereo_abi.h", HERE / "stereo_adapter.h", HERE / "stereo_write_adapter.h"):
        shutil.copyfile(path, link / path.name)
    module = HERE / "stereo.vive"
    return archive_exports(link, native, runtime, cc, "stereo_abi.h", "libvive_aac_encoder_stereo.a",
                           [(module, ROOTS, (module,))])
