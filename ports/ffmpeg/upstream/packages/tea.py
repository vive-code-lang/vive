"""Register FFmpeg's TEA and XTEA public APIs over the shared Surface block modes."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import NativeLibrary
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avutil/tea"
ROOTS = ("av_tea_key", "av_tea_blocks")
LIBRARY = NativeLibrary(HERE, "vive_tea.h", "tea_adapter.h", "VIVE_TEA_LOCAL", "libvive_tea.a",
                        ((HERE / "cipher.vive", ROOTS, ()),))


def library(out, compiler, cc, runtime, *, local_exports=False):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE.parent / "overlap_view.h", out / "overlap_view.h")
    return LIBRARY.build(out, runtime.parent, compiler, cc, local_exports)


package = Package("tea", "avutil/tea/ffmpeg.patch", "libavutil/tea", ROOTS, library, (),
                  additional_callers=(("libavutil/xtea", ROOTS),))
