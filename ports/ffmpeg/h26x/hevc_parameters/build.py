"""Build HEVC parameter-set parsing from its Surface sources."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

ROOTS = ("hevc_short_term_rps",)
FLAGS = ("--enable-parser=hevc", "--enable-decoder=hevc", "--enable-demuxer=hevc,mov,mpegts",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_hevc_parameters.h", "hevc_short_term_rps_adapter.h"):
        copyfile(HERE / header, out / header)
    copyfile(HERE.parent / "bit_context.h", out / "bit_context.h")
    source = HERE / "rps.vive"
    return archive_exports(out, native, runtime, cc, "vive_hevc_parameters.h",
                           "libvive_hevc_parameters.a", [(source, ROOTS, ())], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
