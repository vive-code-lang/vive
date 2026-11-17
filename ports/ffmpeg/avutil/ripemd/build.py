from pathlib import Path
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("ripe_init", "ripe_absorb", "ripe_final")


def library(link, compiler, cc, runtime):
    return archive_exports(link, compiler, runtime, cc, HERE / "ripemd_vive.h", "libvive_ripemd.a",
                           ((HERE / "stream.vive", ROOTS, ()),))
