"""Build the portable I0 polynomial and FFmpeg's libm exponential boundary."""
from pathlib import Path
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent


def library(link, compiler, cc, runtime):
    source = HERE / "bessel.vive"
    return archive_exports(link, compiler, runtime, cc, HERE / "bessel_vive.h", "libvive_bessel.a",
                           ((source, ("bessel_i0",), (source,)),), flags=("-ffp-contract=off",))
