"""Build FFmpeg's checked DTS fixed-point arithmetic."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary

NORMS = (13, 16, 20, 21, 23)
PRODUCTS = (15, 16, 17, 22, 23, 31, 32)
ENTRIES = {"norm__": "normalize", "mul__": "multiply",
           **{f"norm{i}": f"norm{i}" for i in NORMS},
           **{f"mul{i}": f"mul{i}" for i in PRODUCTS}, "clip23": "clip23"}
ROOTS = tuple("dca_" + name for name in ENTRIES.values())
LIBRARY = NativeLibrary(HERE, "dca_fixed.h", "dca_fixed_adapter.h",
                        "VIVE_DCA_FIXED_LOCAL", "libvive_dca_fixed.a",
                        ((HERE / "math.vive", ROOTS, ()),
                         (HERE / "history.vive", ("dca_history",), ())))

if __name__ == "__main__":
    LIBRARY.main(__doc__)
