"""Build the public libavutil HDR10+ T.35 parser and writer."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

ROOTS = ("hdrplus_size", "hdrplus_transfer")
FLAGS = ("--enable-parser=hevc", "--enable-decoder=hevc", "--enable-demuxer=hevc,mov,mpegts",
         "--enable-bsf=extract_extradata", "--enable-encoder=rawvideo", "--enable-muxer=framecrc")


def library(out, native, cc, runtime, flags=()):
    headers = out / "hdr_plus"
    headers.mkdir(parents=True, exist_ok=True)
    for name in ("vive_hdrplus.h", "fields.h", "hdr_plus_adapter.h"):
        copyfile(HERE / name, headers / name)
    module = HERE / "codec.vive"
    return archive_exports(out, native, runtime, cc, "hdr_plus/vive_hdrplus.h", "libvive_hdr_plus.a",
                           [(module, ROOTS, (module,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
