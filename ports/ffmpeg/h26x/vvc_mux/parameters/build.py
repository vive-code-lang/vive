"""Install the Surface readers used to construct VVC muxer configuration records."""
from pathlib import Path
from shutil import copyfile

HERE = Path(__file__).resolve().parent
ROOTS = ("mux_vvc_vps", "mux_vvc_sps", "mux_vvc_pps")


def prepare(out):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_vvc_mux_parameters.h", "vvc_mux_parameters.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parents[1] / "bit_context.h", out / "h26x_bit_context.h")
    module = HERE / "parameters.vive"
    return [(module, ROOTS, (module,))]
