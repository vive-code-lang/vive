"""Build the checked AES implementation behind FFmpeg's architecture dispatch."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import NativeLibrary
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avutil/aes"
ROOTS = ("av_aes_schedule", "av_aes_blocks", "av_aes_aliased")
LIBRARY = NativeLibrary(HERE, "vive_aes.h", "aes_adapter.h", "VIVE_AES_LOCAL", "libvive_aes.a",
                        ((HERE / "aes.vive", ROOTS, ()),))


def library(out, compiler, cc, runtime, *, local_exports=False, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE.parent / "overlap_view.h", out / "overlap_view.h")
    return LIBRARY.build(out, runtime.parent, compiler, cc, local_exports, flags=flags)


package = Package("aes", "avutil/aes/ffmpeg.patch", "libavutil/aes", ROOTS, library, ())
