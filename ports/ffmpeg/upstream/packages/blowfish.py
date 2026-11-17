"""Register the checked Blowfish key schedule, Feistel rounds and block modes."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import NativeLibrary
from . import Package

HERE = Path(__file__).resolve().parents[2] / "avutil/blowfish"
ROOTS = ("av_blowfish_key", "av_blowfish_rounds", "av_blowfish_blocks")
LIBRARY = NativeLibrary(HERE, "vive_blowfish.h", "blowfish_adapter.h", "VIVE_BLOWFISH_LOCAL",
                        "libvive_blowfish.a", ((HERE / "cipher.vive", ROOTS, ()),))


def library(out, compiler, cc, runtime, *, local_exports=False):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE.parent / "overlap_view.h", out / "overlap_view.h")
    return LIBRARY.build(out, runtime.parent, compiler, cc, local_exports)


package = Package("blowfish", "avutil/blowfish/ffmpeg.patch", "libavutil/blowfish", ROOTS, library, ())
