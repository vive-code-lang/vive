"""Install the Surface parameter-set readers used by the HEVC container muxers."""
from pathlib import Path
from shutil import copyfile

HERE = Path(__file__).resolve().parent
ROOTS = ("mux_hevc_vps", "mux_hevc_sps", "mux_hevc_pps")


def prepare(out):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("hevc_mux_parameters.h", "vive_hevc_mux_parameters.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parents[1] / "bit_context.h", out / "h26x_bit_context.h")
    params, syntax = HERE / "parameters.vive", HERE / "syntax.vive"
    return [(params, ROOTS, (params, syntax))]
