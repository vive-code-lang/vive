"""Build the scaler's palette and XYZ table transformations."""
from pathlib import Path

from avutil.local_exports import archive_exports
from .xyz import metadata as xyz

HERE = Path(__file__).resolve().parent
PALETTE = ("sws_table_palette",)
GROUPS = ((HERE / "palette.vive", PALETTE, ()), *xyz.GROUPS)
ROOTS = tuple(name for _, names, _ in GROUPS for name in names)


def library(out, native, cc, runtime):
    return archive_exports(out, native, runtime, cc, "vive_swscale_pixel_tables.h",
                           "libvive_swscale_pixel_tables.a", GROUPS, ("-include", out / xyz.PUBLIC_HEADER),
                           headers=(HERE / "vive_swscale_pixel_tables.h", HERE / "swscale_palette_table.h", *xyz.HEADERS))
