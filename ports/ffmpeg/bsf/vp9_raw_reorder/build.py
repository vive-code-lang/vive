"""Build the registered VP9 decode/display reorder queue."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary

groups = [(HERE / "wire.vive", ("vp9_reorder_show",), ()),
          (HERE / "order.vive", ("vp9_reorder_admit", "vp9_reorder_filter", "vp9_reorder_flush"),
           (HERE / "order.vive",))]

LIBRARY = NativeLibrary(HERE, "vp9_reorder_vive.h", "vp9_reorder_adapter.h",
                        "VIVE_VP9_REORDER_LOCAL", "libvive_vp9_reorder.a", tuple(groups))
library = LIBRARY.build

if __name__ == "__main__":
    LIBRARY.main(__doc__)
