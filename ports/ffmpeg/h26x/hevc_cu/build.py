"""Build the HEVC coding-block traversal for the registered software decoder."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MODULES = {"tree.vive": ("hevc_coding_tree",), "unit.vive": ("hevc_coding_unit", "hevc_cu_fill", "hevc_cu_depth")}
ROOTS = tuple(name for names in MODULES.values() for name in names)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_hevc_cu.h", "hevc_cu_context.h", "hevc_tree_adapter.h", "hevc_coding_unit_adapter.h"):
        copyfile(HERE / header, out / header)
    groups = [(HERE / file, names, (HERE / file,)) for file, names in MODULES.items()]
    return archive_exports(out, native, runtime, cc, "vive_hevc_cu.h", "libvive_hevc_cu.a",
                           groups)
