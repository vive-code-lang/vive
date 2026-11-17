from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports

ROOTS = ("vp9_superblock", "vp9_tile_bounds")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    source = HERE / "walk.vive"
    header = "vp9_walk.h"
    for name in (header, "vp9_walk_host.h"):
        copyfile(HERE / name, out / name)
    return archive_exports(out, compiler, runtime, cc, header, "libvive_vp9_blocks.a",
                           [(source, ROOTS, (source,))])
