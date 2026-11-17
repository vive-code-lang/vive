"""Build the registered FFmpeg AVFrame Surface implementation."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
ROOTS = {
    "lifetime": ("frame_alloc", "frame_unref", "frame_free", "frame_move", "frame_properties", "frame_ref", "frame_replace", "frame_clone"),
    "storage": ("frame_alignment", "frame_storage"),
    "access": ("frame_copy_bytes", "frame_new_side_ref", "frame_new_side", "frame_side", "frame_remove_side", "frame_writable", "frame_plane_buffer", "frame_copy", "frame_make_writable"),
    "crop": ("frame_crop",),
}


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "vive_frame.h", link / "vive_frame.h")
    macros = []
    for name, _, values in checked_tables(compiler, HERE / "fields.vive"):
        members = bytes(values).decode("ascii").split()
        macros.append(f"#define {name.upper()}(X) " + " ".join(f"X({member})" for member in members))
    (link / "frame_fields.h").write_text("\n".join(macros) + "\n")
    groups = []
    for name, entries in ROOTS.items():
        source = HERE / (name + ".vive")
        groups.append((source, entries, (source,)))
    return archive_exports(link, compiler, runtime, cc, "vive_frame.h", "libvive_frame.a", groups)
