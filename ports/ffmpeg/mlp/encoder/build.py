"""Build the shared sample-analysis workers used by the MLP and TrueHD encoders."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
SIGNALS = ("mlp_encode_plane", "mlp_plane_mask", "mlp_zero_shift", "mlp_shift_plane",
           "mlp_coeff_width", "mlp_encode_noise")


MODULES = {
    "signals": SIGNALS,
    "model": ("mlp_fit_model",),
    "access": ("mlp_write_unit",),
    "analysis": ("mlp_analyze_interval", "mlp_replay_interval", "mlp_major_snapshot", "mlp_header_widths"),
    "changes": ("mlp_parameter_changes",),
    "configure": ("mlp_encode_settings", "mlp_stream_range", "mlp_reset_block", "mlp_reset_channels"),
    "lifecycle": ("mlp_encode_lifecycle",),
    "codebook": ("mlp_choose_offsets",),
    "path": ("mlp_codebook_path",),
    "filter": ("mlp_predict_block",),
    "wire": ("mlp_write_major", "mlp_write_residuals"),
    "parameters": ("mlp_write_restart", "mlp_write_parameters"),
    "substream": ("mlp_write_substream",),
    "matrix": ("mlp_matrix_stats_init", "mlp_matrix_stats", "mlp_choose_matrix", "mlp_matrix_plane"),
}


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    shared = HERE.parents[1] / "lpc"
    for name in ("lpc_arithmetic.h", "lpc_rounding.h"):
        copyfile(shared / name, out / name)
    for header in HERE.glob("mlp_*.h"):
        copyfile(header, out / header.name)
    groups = []
    for module, roots in MODULES.items():
        source = HERE / (module + ".vive")
        grants = ()
        if module in ("substream", "lifecycle", "analysis", "access"):
            grants = (source,)
        elif module == "model":
            grants = (shared / "lpc_math.vive",)
        groups.append((source, roots, grants))
    return archive_exports(out, compiler, runtime, cc, "mlp_encoder.h", "libvive_mlp_encode.a", groups,
                           asm_modules={HERE / "model.vive": (shared / "lpc_rvv.vive",)})
