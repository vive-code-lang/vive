"""Build libavutil's public Adler-32 entry point from the shared Surface implementation."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package


def library(out, compiler, cc, runtime):
    header = "vive_adler32.h"
    copyfile(Path(__file__).resolve().parents[2] / "avutil/adler32" / header, out / header)
    source = runtime.parent / "std/adler32.vive"
    return archive_exports(out, compiler, runtime, cc, header, "libvive_adler32.a",
                           [(source, ("adler32_update",), ())])


package = Package("adler32", "avutil/adler32/ffmpeg.patch", "libavutil/adler32",
                  ("adler32_update",), library, ())
