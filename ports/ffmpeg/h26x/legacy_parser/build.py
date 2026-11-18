"""Build the H.261 and H.263 elementary-stream parser callbacks."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

ROOTS = ("short_picture_parse",)
FLAGS = ("--enable-parser=h261,h263", "--enable-decoder=h261,h263,rawvideo",
         "--enable-encoder=h261,h263", "--enable-demuxer=h261,h263,rawvideo",
         "--enable-muxer=h261,h263,framecrc,framemd5")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for h in HERE.glob("*.h"):
        copyfile(h, out / h.name)
    src = HERE / "frame.vive"
    return archive_exports(out, native, runtime, cc, "vive_short_picture_parser.h", "libvive_legacy_parser.a",
                           [(src, (*ROOTS, "short_picture_end"), (src,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
