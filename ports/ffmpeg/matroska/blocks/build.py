"""Build registered Matroska packet queue and buffer roots."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
QUEUE = ("mkv_queue_push", "mkv_queue_pop", "mkv_queue_clear")
FRAME = ("mkv_frame_buffer",)
ROOTS = (*QUEUE, *FRAME)


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    delivery, frames = HERE.parent / "delivery", HERE.parent / "frames"
    for source in (HERE / "mkv_blocks.h", delivery / "mkv_delivery.h", delivery / "mkv_delivery_adapter.h",
                   frames / "mkv_frame.h", frames / "mkv_frame_adapter.h"):
        copyfile(source, link / source.name)
    queue, frame = delivery / "queue.vive", frames / "acquire.vive"
    return archive_exports(link, native, runtime, cc, "mkv_blocks.h", "libvive_mkv_blocks.a",
                           ((queue, QUEUE, (queue,)), (frame, FRAME, (frame,))))
