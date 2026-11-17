"""Build FFmpeg's public Camellia schedule and block cipher from Surface."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import NativeLibrary
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avutil/camellia"
ROOTS = ("av_camellia_schedule", "av_camellia_blocks")
LIBRARY = NativeLibrary(HERE, "vive_camellia.h", "camellia_adapter.h", "VIVE_CAMELLIA_LOCAL",
                        "libvive_camellia.a", ((HERE / "cipher.vive", ROOTS, ()),))


def library(out, compiler, cc, runtime, *, local_exports=False):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE.parent / "overlap_view.h", out / "overlap_view.h")
    return LIBRARY.build(out, runtime.parent, compiler, cc, local_exports)


package = Package("camellia", "avutil/camellia/ffmpeg.patch", "libavutil/camellia", ROOTS, library, ())
