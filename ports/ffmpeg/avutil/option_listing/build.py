"""Build the Surface AVOption help listing."""
from pathlib import Path

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("ff_list_append", "ff_list_show")


def library(out, compiler, cc, runtime):
    fmt = HERE / "format.vive"
    listing = HERE / "listing.vive"
    return archive_exports(out, compiler, runtime, cc, "vive_opt_listing.h", "libvive_opt_listing.a",
                           [(fmt, ("ff_list_number_label", "ff_list_append"), (fmt,)),
                            (listing, ("ff_list_show",), (fmt, listing))],
                           flags=("-frounding-math", "-ffp-contract=off"),
                           headers=(HERE / name for name in ("vive_opt_listing.h", "listing_adapter.h")))
