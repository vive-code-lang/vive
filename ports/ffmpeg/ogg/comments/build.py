"""Build the shared VorbisComment reader and writer for libavformat."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
READ = ("vorbis_comments_read", "vorbis_comments_stream")
WRITE = ("vorbis_comments_write", "vorbis_comments_length", "vorbis_comments_tag")
CALLERS = {"libavformat/oggparsevorbis": READ, "libavformat/vorbiscomment": WRITE}


def library(out, compiler, cc, runtime):
    headers = out / "vorbis_comments"
    headers.mkdir(parents=True, exist_ok=True)
    for name in ("read_abi.h", "read_host.h", "comments_abi.h", "comments_host.h"):
        shutil.copyfile(HERE / name, headers / name)
    read, write = HERE / "read.vive", HERE / "comments.vive"
    groups = [(read, (*READ, "vorbis_comments_header"), (read,)), (write, WRITE, (write,))]
    return archive_exports(out, compiler, runtime, cc, "vorbis_comments/read_abi.h",
                           "libvive_vorbis_comments.a", groups)
