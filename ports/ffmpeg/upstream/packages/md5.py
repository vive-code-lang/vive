"""Install the public AVMD5 implementation and preserve FFmpeg's opaque state layout."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package


HERE = Path(__file__).resolve().parents[2] / "avutil/md5"
ROOTS = tuple("av_md5_" + op for op in ("init", "update", "update_overlap", "finish", "digest"))


def library(out, compiler, cc, runtime):
    for header in (HERE / "vive_md5.h", HERE / "md5_adapter.h", HERE.parent / "overlap_view.h"):
        copyfile(header, out / header.name)
    return archive_exports(out, compiler, runtime, cc, "vive_md5.h", "libvive_md5.a",
                           [(HERE / "md5.vive", ROOTS, ())])


package = Package("md5", "avutil/md5/ffmpeg.patch", "libavutil/md5", ROOTS, library, ())
