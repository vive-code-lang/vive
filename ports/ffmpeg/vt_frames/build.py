"""Compile the CoreVideo pixel format, frame pool and mapping procedures."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
GROUPS = {
    "formats": ("vt_from_cv", "vt_to_cv", "vt_format_supported", "vt_constraints", "vt_transfer_formats", "vt_device_open"),
    "flags": ("vt_map_lock",),
    "attachments": ("vt_color_value", "vt_set_attachments"),
    "pool": ("vt_pool_init", "vt_pool_finish", "vt_pool_buffer", "vt_frame_get"),
    "mapping": ("vt_map_from", "vt_transfer", "vt_map_frame"),
}
# Map lookup and creation can also be called from another Surface procedure.
CALLERS = tuple(name for group in GROUPS.values() for name in group
                if name not in ("vt_format_supported", "vt_map_lock", "vt_map_frame"))


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    api = "vt_frames_api.h"
    for path in HERE.glob("*.h"):
        copyfile(path, out / path.name)
    sources = {stem: HERE / (stem + ".vive") for stem in GROUPS}
    grants = {"formats": ("formats",), "flags": (), "pool": ("pool", "formats"), "mapping": ("mapping",),
              "attachments": ("attachments",)}
    groups = [(sources[stem], roots, tuple(sources[module] for module in grants[stem]))
              for stem, roots in GROUPS.items()]
    return archive_exports(out, compiler, runtime, cc, api, "libvive_vt_frames.a",
                           groups, value_roots=("vt_map_lock",))
