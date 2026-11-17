"""Install the HEVC slice-segment header in the registered software decoder."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("hevc_slice_head", "hevc_slice_tail")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_hevc_slice_header.h"
    for name in (header, "slice_header_job.h", "hevc_slice_header_adapter.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "bit_context.h", out / "h26x_bit_context.h")
    source = HERE / "slice.vive"
    return archive_exports(out, native, runtime, cc, header, "libvive_hevc_slice_header.a",
                           [(source, ROOTS, (source,))])
