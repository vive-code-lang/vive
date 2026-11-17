"""Build the Surface VVC per-frame context and reference lifecycle."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

ROOTS = ("vvc_context_open", "vvc_context_close", "vvc_context_setup")
FLAGS = ("--enable-parser=vvc", "--enable-decoder=vvc", "--enable-demuxer=vvc,mov",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc,rawvideo")


def library(out, native, cc, runtime, flags=()):
    headers = out / "vvc_frame_context"
    headers.mkdir(exist_ok=True, parents=True)
    for name in ("vive_vvc_frame_context.h", "adapter.h"):
        copyfile(HERE / name, headers / name)
    src = HERE / "context.vive"
    return archive_exports(out, native, runtime, cc, "vvc_frame_context/vive_vvc_frame_context.h", "libvive_vvc_frame_context.a",
                           [(src, ROOTS, (src,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
