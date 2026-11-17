"""Build the checked Matroska block size parser for the registered demuxer."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("mkv_block_sizes",)


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "mkv_laces.h", link / "mkv_laces.h")
    return archive_exports(link, native, runtime, cc, "mkv_laces.h", "libvive_mkv_laces.a",
                           ((HERE.parent / "lace.vive", ROOTS, ()),))
