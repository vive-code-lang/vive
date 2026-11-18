from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports

GROUPS = {"block": ("vp9_decode_leaf",), "filter": ("vp9_edge_masks",),
          "storage": ("vp9_clear_nnz", "vp9_mark_skipped", "vp9_filter_level", "vp9_copy_overhang")}
ROOTS = tuple(name for group in GROUPS.values() for name in group)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vp9_block.h"
    for name in (header, "vp9_block_host.h"):
        copyfile(HERE / name, out / name)
    return archive_exports(out, compiler, runtime, cc, header, "libvive_vp9_block_decode.a",
                           [(HERE / (source + ".vive"), roots, (HERE / "block.vive",) if source == "block" else ())
                            for source, roots in GROUPS.items()])
