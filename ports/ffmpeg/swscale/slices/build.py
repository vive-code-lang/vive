"""Build libswscale's checked vertical row-window planner."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
WINDOWS = ("sws_rotate_window", "sws_bind_window", "sws_ring_capacity", "sws_neutral_line")
CHAIN = ("sws_build_chain", "sws_release_chain")
ROOTS = WINDOWS + CHAIN


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_sws_slices.h", "swscale_slices.h", "swscale_storage.h", "swscale_chain.h"):
        copyfile(HERE / header, out / header)
    chain = HERE / "chain.vive"
    return archive_exports(out, native, runtime, cc, "vive_sws_slices.h", "libvive_sws_slices.a",
                           [(HERE / "windows.vive", WINDOWS, ()), (chain, CHAIN, (chain, HERE / "storage.vive"))])
