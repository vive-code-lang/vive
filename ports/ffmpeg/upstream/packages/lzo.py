"""Public libavutil LZO1X decompression."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avutil/lzo"
ROOTS = ("lzo_decode",)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in (HERE / "vive_lzo.h", HERE / "lzo_adapter.h", HERE.parent / "overlap_view.h"):
        copyfile(header, out / header.name)
    return archive_exports(out, compiler, runtime, cc, "vive_lzo.h", "libvive_lzo.a",
                           ((HERE / "decode.vive", ROOTS, ()),))


package = Package("lzo", "avutil/lzo/ffmpeg.patch", "libavutil/lzo", ROOTS, library, ())
