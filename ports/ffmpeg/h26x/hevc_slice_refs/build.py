"""Install HEVC slice prediction weights and long-term reference syntax in the software decoder."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("hevc_slice_weights", "hevc_slice_long_term")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_hevc_slice_refs.h"
    for name in (header, "hevc_slice_refs_adapter.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "bit_context.h", out / "h26x_bit_context.h")
    source = HERE / "syntax.vive"
    return archive_exports(out, native, runtime, cc, header, "libvive_hevc_slice_refs.a",
                           [(source, ROOTS, (source,))])
