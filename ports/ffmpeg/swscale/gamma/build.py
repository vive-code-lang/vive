"""Build the checked libswscale gamma and inverse-gamma passes."""
from pathlib import Path

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("sws_gamma_init", "sws_gamma_rows", "sws_gamma_pixels")


def library(out, native, cc, runtime):
    source = HERE / "gamma.vive"
    return archive_exports(out, native, runtime, cc, "vive_swscale_gamma.h",
                           "libvive_swscale_gamma.a", [(source, ROOTS, (source,))],
                           headers=(HERE / name for name in ("vive_swscale_gamma.h", "swscale_gamma.h")))
