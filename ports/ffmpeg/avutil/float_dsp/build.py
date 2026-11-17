"""Build the registered FFmpeg floating DSP and its ordered dot products."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MAPS = ("fdsp_map_f32", "fdsp_map_f64", "fdsp_pairs", "fdsp_butterflies")
DOT = "dsp_dot_bits"


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_float_dsp.h", "float_dsp_features.h", "float_dsp_adapter.h", "float_scalarproduct_adapter.h"):
        copyfile(HERE / header, out / header)
    copyfile(HERE.parent / "overlap_view.h", out / "overlap_view.h")
    maps, dot, rvv = (HERE / name for name in ("maps.vive", "dot.vive", "rvv.vive"))
    groups = ((maps, MAPS, (maps,)), (dot, (DOT,), (dot,)),
              (rvv, ("dsp_rvv_chunk",), ()), (HERE / "selection.vive", ("fdsp_select",), ()))
    asm = {maps: (HERE / "x86.vive", HERE / "arm.vive", HERE / "power.vive", rvv),
           dot: (dot, rvv, HERE / "arm.vive"), rvv: (rvv,)}
    return archive_exports(out, compiler, runtime, cc, "vive_float_dsp.h", "libvive_float_dsp.a",
                           groups, flags=("-fno-math-errno",), asm_modules=asm)
