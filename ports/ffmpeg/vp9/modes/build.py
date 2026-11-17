from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from vpx_range.bindings import install_cursor

GROUPS = {"common": ("vp9_segment", "vp9_segment_minimum", "vp9_store_segment", "vp9_block_flags"),
          "intra": ("vp9_intra_modes",), "references": ("vp9_block_refs",),
          "inter": ("vp9_inter_modes",),
          "commit": ("vp9_mode_edge", "vp9_motion_edge", "vp9_store_mvmap")}
ROOTS = tuple(name for group in GROUPS.values() for name in group)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    install_cursor(out)
    header = "vp9_modes.h"
    for name in (header, "vp9_modes_host.h"):
        copyfile(HERE / name, out / name)
    return archive_exports(out, compiler, runtime, cc, header, "libvive_vp9_modes.a",
                           [(HERE / (source + ".vive"), roots, (HERE / "inter.vive",) if source == "inter" else ())
                            for source, roots in GROUPS.items()])
