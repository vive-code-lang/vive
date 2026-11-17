"""Checked blocking message queues for FFmpeg's scheduler and FIFO muxer."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = tuple("avmq_" + n for n in ("open", "close", "count", "transfer", "notify", "flush", "dispose"))


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_threadmessage.h"
    shutil.copyfile(HERE / header, link / header)
    source = HERE / "queue.vive"
    return archive_exports(link,compiler,runtime,cc,header,"libvive_threadmessage.a",
                           ((source,(*ROOTS,"avmq_fits"),(source,)),))
