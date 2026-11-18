"""Build all rounded and unrounded HpelDSP prediction and averaging callbacks."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import NativeLibrary

ROOTS = ("hpel_predict", "hpel_predict_shared")
LIBRARY = NativeLibrary(HERE, "hpel_vive.h", "hpel_adapter.h", "VIVE_HPEL_LOCAL",
                        "libvive_hpel.a", ((HERE / "predict.vive", ROOTS, ()),))

if __name__ == "__main__":
    LIBRARY.main(__doc__)
