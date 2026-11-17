"""Build the Surface extradata path used by FFmpeg's HEVC Quick Sync encoder."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports

ROOTS = ("hevc_qsv_header", "hevc_qsv_prepend")
FLAGS = ("--enable-parser=hevc", "--enable-decoder=hevc", "--enable-demuxer=hevc",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_hevc_qsv_header.h", "qsv_header_adapter.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "header.vive"
    return archive_exports(out, native, runtime, cc, "vive_hevc_qsv_header.h",
                           "libvive_hevc_qsv_header.a", [(source, ROOTS, (source,))], flags)


if __name__ == "__main__":
    from bsf import annexb_build

    def build(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, build, version3=False)
