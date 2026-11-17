"""The send queue, both receive ABIs and the null filter that forwards from it."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "bsf/packet_queue"
ROOTS = ("bsf_queue_send", "bsf_queue_receive")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_bsf_queue.h", "bsf_queue_adapter.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "queue.vive"
    return archive_exports(out, native, runtime, cc, "vive_bsf_queue.h", "libvive_bsf_queue.a",
                           [(source, (*ROOTS, "bsf_queue_ready"), (source,))])


package = Package("bsf-queue", "bsf/packet_queue/ffmpeg.patch", "libavcodec/bsf", ROOTS,
                  library, ("--enable-bsf=null",), additional_callers=(("libavcodec/bsf/null", ()),))
