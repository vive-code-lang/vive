"""Build AVFoundation source selection and capture-session orchestration."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
NAMES = ("avfi_url","avfi_header")


def library(out,native,cc,runtime):
    out.mkdir(parents=True,exist_ok=True)
    copyfile(HERE / "vive_avfi.h",out / "vive_avfi.h")
    src=HERE / "select.vive"
    return archive_exports(out,native,runtime,cc,"vive_avfi.h","libvive_avfi.a",[(src,NAMES,(src,))])
