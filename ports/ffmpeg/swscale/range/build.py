"""Compile the libswscale limited/full-range affine transforms."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("sws_range_setup", "sws_range_plane")


def library(out, native, cc, runtime):
    out.mkdir(exist_ok=True, parents=True)
    for header in ("vive_sws_range.h", "swscale_ranges.h", "swscale_range_dispatch.h"):
        copyfile(HERE / header, out / header)
    return archive_exports(out, native, runtime, cc, "vive_sws_range.h", "libvive_sws_range.a",
                           [(HERE / "range.vive", ROOTS, ())])
