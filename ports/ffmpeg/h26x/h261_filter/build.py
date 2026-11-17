"""Build the H.261 motion-compensation loop filter in FFmpeg."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

ROOTS = ("h261_filter_macroblock",)
FLAGS = ("--enable-parser=h261", "--enable-decoder=h261,rawvideo", "--enable-encoder=h261",
         "--enable-demuxer=h261,rawvideo", "--enable-muxer=h261,framemd5,framecrc")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for h in HERE.glob("*.h"):
        copyfile(h, out / h.name)
    source = HERE / "filter.vive"
    return archive_exports(out, native, runtime, cc, "vive_h261_filter.h", "libvive_h261_filter.a",
                           [(source, ROOTS, ())], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
