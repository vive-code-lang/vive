"""The generic callback FIFO and the audio FIFO built on its public operations."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from . import Package

AVUTIL = Path(__file__).resolve().parents[2] / "avutil"


def queue(name, entries):
    directory = AVUTIL / name
    source = directory / (name + ".vive")
    header = f"vive_{name}.h"

    def library(link, compiler, cc, runtime):
        link.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(directory / header, link / header)
        return archive_exports(link, compiler, runtime, cc, header, f"libvive_{name}.a",
                               ((source, entries, (source,)),))
    return Package(name.replace("_", "-"), f"avutil/{name}/ffmpeg.patch", "libavutil/" + name,
                   entries, library, ())


packages = (
    queue("fifo", ("fifo_init", "fifo_levels", "fifo_growth", "fifo_capacity", "fifo_relocate",
                   "fifo_write_data", "fifo_peek_data", "fifo_internal_data", "fifo_drain", "fifo_callback")),
    queue("audio_fifo", ("audio_layout", "audio_planes_new", "audio_planes_free", "audio_planes_grow",
                         "audio_write", "audio_read", "audio_reset")),
)
