"""Build the checked generic pooled container queue and its frame transfer."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("cf_alloc", "cf_free", "cf_destroy", "cf_init_entry", "cf_used", "cf_peek",
         "cf_access", "cf_range", "cf_drain", "cf_frame_transfer")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "vive_container_fifo.h", link / "vive_container_fifo.h")
    source = HERE / "fifo.vive"
    return archive_exports(link, compiler, runtime, cc, "vive_container_fifo.h", "libvive_container_fifo.a",
                           [(source, ROOTS, (source,))])
