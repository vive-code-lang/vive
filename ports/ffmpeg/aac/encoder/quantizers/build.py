"""Checked AAC encoder quantizers routines."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('aacqf_bound', 'aacqf_fast', 'aacqf_special')


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for path in (HERE / "quantizers_abi.h", HERE / "quantizers_adapter.h"):
        shutil.copyfile(path, link / path.name)
    module = HERE / "quantizers.vive"
    return archive_exports(link, native, runtime, cc, "quantizers_abi.h", "libvive_aac_encoder_quantizers.a",
                           [(module, ROOTS, (module,))])
