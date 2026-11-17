"""Build the Surface VVC decoder's supplementary metadata and lifecycle."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

ROOTS = ("vvc_sei_decode", "vvc_sei_replace", "vvc_sei_reset")
FLAGS = ("--enable-parser=vvc", "--enable-decoder=vvc", "--enable-demuxer=vvc,mov",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc,rawvideo")


def library(out, native, cc, runtime, flags=()):
    headers = out / "vvc_sei"
    headers.mkdir(exist_ok=True, parents=True)
    for name in ("vive_vvc_sei.h", "adapter.h"):
        copyfile(HERE / name, headers / name)
    src = HERE / "messages.vive"
    return archive_exports(out, native, runtime, cc, "vvc_sei/vive_vvc_sei.h", "libvive_vvc_sei.a",
                           [(src, ROOTS, (src,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
