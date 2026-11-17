"""Build the VP codec configuration record shared by MOV and VideoToolbox."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
RECORD = ("vpcc_chroma", "vpcc_record")
ROOTS = (*RECORD, "vpcc_features")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    api = "vpcc_api.h"
    for name in (api, "vpcc_pixel.h", "vpcc_format.h", "vpcc_videotoolbox.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "config.vive"
    return archive_exports(out, compiler, runtime, cc, api, "libvive_vpcc.a",
                           ((source, ROOTS, (source,)),), value_roots=("vpcc_chroma",))
