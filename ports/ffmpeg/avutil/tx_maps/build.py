from pathlib import Path
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = tuple("tx_map_" + kind for kind in ("pfa", "factors", "compound", "radix", "inplace", "parity", "identity_or_reverse", "invert"))


def library(link, compiler, cc, runtime):
    return archive_exports(link, compiler, runtime, cc, HERE / "tx_maps_vive.h", "libvive_tx_maps.a",
                           ((HERE / "maps.vive", ROOTS, ()),))
