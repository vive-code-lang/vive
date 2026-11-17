"""Build the checked EBML reader used by Matroska elements, tracks and cues."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOT = "mkv_read_number"


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "mkv_ebml.h", link / "mkv_ebml.h")
    reader = HERE / "input.vive"
    groups = ((HERE.parent / "ebml.vive", ("mkv_vint_prefix",), ()), (reader, (ROOT,), (reader,)))
    return archive_exports(link, native, runtime, cc, "mkv_ebml.h", "libvive_mkv_ebml.a", groups,
                           procedures={"mkv_vint_prefix": "ebml_prefix"})
