"""Build the registered prores and prores_aw software encoder callbacks."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary

groups = (
    (HERE / "policy.vive", ("prores_aw_config", "prores_aw_capacity", "prores_aw_quantizers"), ()),
    (HERE / "pixels.vive", ("prores_aw_blocks", "prores_aw_alpha_samples"), ()),
    (HERE / "coefficients.vive", ("prores_aw_coefficients",), ()),
    (HERE / "alpha.vive", ("prores_aw_alpha",), ()),
    (HERE / "frame.vive", ("prores_aw_encode",), (HERE / "frame.vive",)),
)
ROOTS = tuple(name for _, names, _ in groups for name in names)
LIBRARY = NativeLibrary(HERE, "aw_encoder_vive.h", "aw_encoder_adapter.h",
                        "VIVE_PRORES_AW_LOCAL", "libvive_prores_aw.a", groups)

if __name__ == "__main__":
    LIBRARY.main(__doc__)
