"""Build checked chroma negotiation and 16.16 scaling increments for libswscale."""
from pathlib import Path

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("swg_chroma", "swg_phase")


def library(out, native, cc, runtime):
    return archive_exports(out, native, runtime, cc, "vive_swscale_grid.h", "libvive_swscale_grid.a",
                           [(HERE / "chroma.vive", ROOTS[:1], (HERE / "chroma.vive",)),
                            (HERE / "phase.vive", ROOTS[1:], ())],
                           headers=(HERE / name for name in ("vive_swscale_grid.h", "swscale_grid_adapter.h")))
