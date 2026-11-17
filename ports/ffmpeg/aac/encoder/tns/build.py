"""Checked AAC encoder temporal noise shaping."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("aacet_encode", "aacet_apply", "aacet_kernel", "aacet_search")


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for path in (HERE / "tns_adapter.h", HERE / "tns_encoder_abi.h"):
        shutil.copyfile(path, link / path.name)
    module = HERE / "filter.vive"
    return archive_exports(link, native, runtime, cc, "tns_encoder_abi.h", "libvive_aac_encoder_tns.a",
                           [(module, ROOTS, (module, HERE.parent / "quant_state/metrics/scalar.vive"))])
