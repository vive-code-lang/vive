"""Build the shared sample-analysis workers used by the MLP and TrueHD encoders."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
SIGNALS = ("mlp_encode_plane", "mlp_plane_mask", "mlp_zero_shift", "mlp_shift_plane",
           "mlp_coeff_width", "mlp_encode_noise")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("mlp_encoder.h", "mlp_signals.h"):
        copyfile(HERE / name, out / name)
    return archive_exports(out, compiler, runtime, cc, "mlp_encoder.h", "libvive_mlp_encode.a",
                           ((HERE / "signals.vive", SIGNALS, ()),
                            (HERE / "codebook.vive", ("mlp_choose_offsets",), ())))
