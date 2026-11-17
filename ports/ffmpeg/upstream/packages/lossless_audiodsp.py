from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "lossless_audio"
ROOTS = ("ll_madd",)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "lossless_audiodsp_exports.h"
    copyfile(HERE / "exports.h", out / header)
    copyfile(HERE / "registered.h", out / "lossless_audiodsp_registered.h")
    return archive_exports(out, native, runtime, cc, header, "libvive_lossless_audiodsp.a",
                           ((HERE / "adaptive.vive", ROOTS, ()),))


package = Package("lossless-audiodsp", "lossless_audio/ffmpeg.patch", "libavcodec/lossless_audiodsp",
                  ROOTS, library, ("--enable-decoder=ape,wmalossless",))
