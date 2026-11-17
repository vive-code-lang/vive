"""Build the checked libavformat seek and index implementation."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
GROUPS = {
    "index": ("seek_index_find", "seek_index_add", "seek_index_reduce", "seek_index_entry"),
    "buffers": ("seek_index_clocks", "seek_index_buffers"),
    "binary": ("seek_binary_frame", "seek_binary_last", "seek_binary_search"),
    "control": ("seek_control_frame", "seek_control_file", "seek_control_flush", "seek_control_rescale_interval"),
}
ROOTS = tuple(name for roots in GROUPS.values() for name in roots)


def library(out, native, cc, runtime):
    headers = out / "format_seek"
    headers.mkdir(exist_ok=True, parents=True)
    groups = []
    for family, roots in GROUPS.items():
        for suffix in ("_abi.h", "_host.h"):
            name = family + suffix
            copyfile(HERE / name, headers / name)
        source = HERE / (family + ".vive")
        groups.append((source, roots, (source,)))
    (headers / "abi.h").write_text("".join(f'#include "{name}_abi.h"\n' for name in GROUPS))
    return archive_exports(out, native, runtime, cc, "format_seek/abi.h", "libvive_format_seek.a", groups)
