"""Build the registered VP8 picture, row worker and prediction plans."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MODULES = {
    "geometry.vive": ("vp8_native_dimension_reset", "vp8_native_picture_layout", "vp8_native_picture_row"),
    "slots.vive": ("vp8_native_frame_slots", "vp8_native_thread_context", "vp8_entropy_bank"),
    "intra.vive": ("vp8_native_intra_edges", "vp8_native_intra_small", "vp8_native_intra_wide"),
    "filter.vive": ("vp8_native_filter_strength", "vp8_native_filter_plane", "vp8_native_idct_block", "vp8_native_idct_plane"),
    "border.vive": ("vp8_native_border_backup", "vp8_native_border_exchange"),
    "workers.vive": ("vp8_axis_bounds", "vp8_axis_advance", "vp8_picture_workers", "vp8_row_workers"),
}
ROOTS = tuple(root for group in MODULES.values() for root in group)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    return archive_exports(out, compiler, runtime, cc, "vp8_native_picture_vive.h",
                           "libvive_vp8_native_picture.a",
                           [(HERE / source, roots, ()) for source, roots in MODULES.items()])
