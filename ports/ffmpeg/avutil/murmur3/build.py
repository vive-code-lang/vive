from pathlib import Path
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("murmur_seed", "murmur_init", "murmur_update", "murmur_finish")


def library(link, compiler, cc, runtime):
    return archive_exports(link, compiler, runtime, cc, HERE / "murmur_vive.h", "libvive_murmur3.a",
                           ((HERE / "murmur.vive", ROOTS, ()),))
