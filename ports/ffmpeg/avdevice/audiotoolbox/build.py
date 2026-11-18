"""Build the registered AudioToolbox output and asynchronous queue workers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
NAMES = ("at_index", "at_open", "at_packet", "at_consumed", "at_close")


def library(out,native,cc,runtime):
    out.mkdir(parents=True,exist_ok=True)
    copyfile(HERE / "vive_at_queue.h", out / "vive_at_queue.h")
    source = HERE / "output.vive"
    return archive_exports(out,native,runtime,cc,"vive_at_queue.h","libvive_at_queue.a",[(source,NAMES,(source,))])
