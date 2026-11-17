"""Build the shared EVC slice header and picture-order derivation in FFmpeg."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.evc_mux.build import FLAGS

ROOTS = ("evc_slice_header", "evc_slice_poc")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_evc_slice.h", "evc_slice_adapter.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "bit_context.h", out / "h26x_bit_context.h")
    header, poc = HERE / "header.vive", HERE / "poc.vive"
    return archive_exports(out, native, runtime, cc, "vive_evc_slice.h", "libvive_evc_slice.a",
                           [(header, ROOTS[:1], (header,)), (poc, ROOTS[1:], ())], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
