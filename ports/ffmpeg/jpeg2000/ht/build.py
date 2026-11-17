"""Build the HTJ2K cleanup, significance propagation and magnitude refinement procedures."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary

GROUPS = ((HERE / "block.vive", ("j2k_ht_header",), ()),
          (HERE / "cleanup.vive", ("j2k_ht_cleanup",), ()),
          (HERE / "refinement.vive", ("j2k_ht_refine", "j2k_ht_reconstruct"), ()))

NATIVE = NativeLibrary(HERE, "j2k_ht.h", "j2k_ht_adapter.h", "VIVE_J2K_HT_LOCAL",
                       "libvive_j2k_ht.a", GROUPS)

if __name__ == "__main__":
    NATIVE.main(__doc__)
