"""Build H.264 CAVLC intra prediction inside FFmpeg's software decoder."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

ROOTS = ("avc_cavlc_intra",)
FLAGS = ("--enable-decoder=h264", "--enable-parser=h264", "--enable-demuxer=h264,mov",
         "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    header = HERE / "vive_cavlc_intra.h"
    for path in (header, HERE / "avc_cavlc_intra_adapter.h", HERE.parent / "bit_context.h",
                 HERE.parent / "intra_modes/avc_intra_diagnostics.h"):
        copyfile(path, out / path.name)
    source = HERE / "prediction.vive"
    return archive_exports(out, native, runtime, cc, header.name, "libvive_avc_cavlc_intra.a",
                           [(source, ROOTS, (source,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
