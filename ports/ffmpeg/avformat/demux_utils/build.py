"""Build the shared demuxing utilities in the pinned FFmpeg object."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = tuple("demux_utils_" + name for name in (
    "parser", "need_parsing", "chapter", "find_stream", "queue_pictures", "add_picture",
    "encode_change", "attach_change", "playback", "command", "avci", "read_extra",
))


def library(out, native, cc, runtime):
    headers = out / "demux_utils"
    headers.mkdir(exist_ok=True, parents=True)
    for name in ("abi.h", "host.h"):
        copyfile(HERE / name, headers / name)
    source = HERE / "demux.vive"
    return archive_exports(out, native, runtime, cc, "demux_utils/abi.h", "libvive_demux_utils.a",
                           [(source, ROOTS, (source,))])
