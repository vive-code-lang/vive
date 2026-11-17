"""Build the VVC CABAC entry points, symmetric references and slice ownership."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

ROOTS = ("vvc_cabac_entries", "vvc_symmetric_refs", "vvc_reserve_slices", "vvc_free_slices")
FLAGS = ("--enable-parser=vvc", "--enable-decoder=vvc", "--enable-demuxer=vvc,mov",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc,rawvideo")


def library(out, native, cc, runtime, flags=()):
    headers = out / "vvc_slice_context"
    headers.mkdir(exist_ok=True, parents=True)
    for name in ("vive_vvc_slice_context.h", "adapter.h"):
        copyfile(HERE / name, headers / name)
    e, r, s = (HERE / f"{name}.vive" for name in ("entries", "references", "storage"))
    return archive_exports(out, native, runtime, cc, "vvc_slice_context/vive_vvc_slice_context.h", "libvive_vvc_slice_context.a",
                           [(e, ROOTS[:1], (e,)), (r, ROOTS[1:2], ()), (s, ROOTS[2:], (s,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
