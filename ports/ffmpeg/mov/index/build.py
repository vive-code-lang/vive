"""Build the registered MOV chunk-offset and sync sample table reader."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("mov_index_table", "mov_index_fill")


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "mov_index.h", link / "mov_index.h")
    source = HERE / "index.vive"
    return archive_exports(link, native, runtime, cc, "mov_index.h", "libvive_mov_index.a",
                           ((source, (*ROOTS, "mov_index_bounded_count"), (source,)),))
