"""Build FFmpeg's checked format lists and reference tracking."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = (
    "ffl_contains", "ffl_make_numbers", "ffl_make_layouts", "ffl_add_formats", "ffl_add_layouts",
    "ffl_all_formats", "ffl_pixels", "ffl_planar", "ffl_empty", "ffl_all_layouts", "ffl_spaces",
    "ffl_range", "ffl_ref_formats", "ffl_unref_formats", "ffl_move_formats", "ffl_ref_layouts",
    "ffl_unref_layouts", "ffl_move_layouts",
)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_filter_format_lists.h", "filter_format_lists_api.h"):
        shutil.copy(HERE / name, out / name)
    source = HERE / "lists.vive"
    return archive_exports(out, compiler, runtime, cc, "vive_filter_format_lists.h",
                           "libvive_filter_format_lists.a", [(source, ROOTS, (source,))])
