"""Build the checked timestamp queue for FFmpeg's audio encoders."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = tuple("audio_queue_" + action for action in ("open", "close", "append", "remove"))


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_audio_queue.h", "audio_queue_api.h"):
        shutil.copyfile(HERE / header, out / header)
    source = HERE / "queue.vive"
    return archive_exports(out, compiler, runtime, cc, "vive_audio_queue.h", "libvive_audio_queue.a",
                           [(source, ROOTS, (source,))])
