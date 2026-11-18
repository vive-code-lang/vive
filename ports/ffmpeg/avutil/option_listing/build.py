"""Build the Surface AVOption help listing."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("ff_list_append", "ff_list_show")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_opt_listing.h", "listing_adapter.h"):
        copyfile(HERE / header, out / header)
    fmt = HERE / "format.vive"
    listing = HERE / "listing.vive"
    return archive_exports(out, compiler, runtime, cc, "vive_opt_listing.h", "libvive_opt_listing.a",
                           [(fmt, ("ff_list_number_label", "ff_list_append"), (fmt,)),
                            (listing, ("ff_list_show",), (fmt, listing))],
                           flags=("-frounding-math", "-ffp-contract=off"))
