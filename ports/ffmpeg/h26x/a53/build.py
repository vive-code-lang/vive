"""Build FFmpeg's A/53 closed-caption encoding and decoding service."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

ROOTS = ("a53_allocation", "a53_write", "a53_read")
FLAGS = ("--enable-decoder=h264,hevc,mpeg2video", "--enable-parser=h264,hevc,mpegvideo",
         "--enable-demuxer=h264,hevc,mpegts", "--enable-muxer=framecrc")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_a53.h", "a53_adapter.h"):
        copyfile(HERE / name, out / name)
    return archive_exports(out, native, runtime, cc, "vive_a53.h", "libvive_a53.a",
                           [(HERE / "captions.vive", ROOTS, ())], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
