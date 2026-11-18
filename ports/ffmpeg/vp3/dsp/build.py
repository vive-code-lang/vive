"""Build the checked VP3, VP4 and Theora inverse transforms, reconstruction and deblocking."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary

GROUPS = {"idct": ("vp3_idct",), "pixels": ("vp3_average",), "filter": ("vp3_filter", "vp3_bounds")}
ROOTS = tuple(root for names in GROUPS.values() for root in names)
LIBRARY = NativeLibrary(HERE, "vp3_dsp_vive.h", "vp3_dsp_adapter.h", "VIVE_VP3_DSP_LOCAL",
                        "libvive_vp3_dsp.a", tuple((HERE / (src + ".vive"), names, ())
                                                   for src, names in GROUPS.items()))
library = LIBRARY.build

if __name__ == "__main__":
    LIBRARY.main(__doc__)
