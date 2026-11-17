"""Build the two registered packet extradata filters."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
REMOVE = ("extra_remove",)
EXTRACT = ("extra_extract", "extra_metadata", "extra_lcevc")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_extradata.h", "extradata_format.h", "extract_adapter.h", "remove_adapter.h"):
        copyfile(HERE / name, out / name)
    groups = [(HERE / "prefix.vive", REMOVE, (HERE / "prefix.vive",)),
              (HERE / "extract.vive", EXTRACT[:1], (HERE / "extract.vive",)),
              (HERE / "units.vive", EXTRACT[1:], (HERE / "units.vive",))]
    return archive_exports(out, native, runtime, cc, "vive_extradata.h", "libvive_bsf_extradata.a", groups)
