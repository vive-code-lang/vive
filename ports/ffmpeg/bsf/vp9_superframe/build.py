"""Build the two registered VP9 packet-framing filters."""
from pathlib import Path

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MERGE = ("vp9_sf_merge", "vp9_sf_flush", "vp9_sf_write", "vp9_sf_copy")
SPLIT = ("vp9_sf_split",)


def library(out, native, cc, runtime):
    merge = HERE / "merge.vive"
    split = HERE / "split.vive"
    return archive_exports(out, native, runtime, cc, "vive_vp9_superframe.h",
                           "libvive_vp9_superframe.a", [(merge, MERGE[:2], (merge,)),
                           (HERE / "wire.vive", MERGE[2:], ()), (split, SPLIT, (split,))],
                           headers=(HERE / name for name in ("vive_vp9_superframe.h", "vp9_sf_merge_adapter.h", "vp9_sf_split_adapter.h")))
