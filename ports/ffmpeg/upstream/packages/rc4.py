"""Build libavutil's public RC4 implementation from its stateful Surface workers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avutil/rc4"
ROOTS = ("av_rc4_key", "av_rc4_stream")


def library(out, compiler, cc, runtime):
    for header in (HERE / "vive_rc4.h", HERE / "rc4_adapter.h", HERE.parent / "overlap_view.h"):
        copyfile(header, out / header.name)
    return archive_exports(out, compiler, runtime, cc, "vive_rc4.h", "libvive_rc4.a",
                           [(HERE / "rc4.vive", ROOTS, ())])


package = Package("rc4", "avutil/rc4/ffmpeg.patch", "libavutil/rc4", ROOTS, library, ())
