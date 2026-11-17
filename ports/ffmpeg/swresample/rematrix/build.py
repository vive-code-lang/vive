"""Export checked matrix builders, row plans, and sample kernels for libswresample."""
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOTS = {
    "layout": ("set_row", "layouts", "limit", "layout", "row", "gain", "scale"),
    "coefficients": ("prepare", "shape", "plan", "pack"),
    "samples": ("accumulate", "store", "pair"),
    "driver": ("process",),
}


def install(out, native, runtime, cc):
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    for header in ("swr_rematrix_vive.h", "swr_rematrix_adapter.h"):
        shutil.copyfile(HERE / header, out / header)
    objects = []
    std = Path(runtime).parent / "std"
    for module, roots in ROOTS.items():
        source = HERE / (module + ".vive")
        names = ["swr_matrix_" + root for root in roots]
        entries = [argument for name in names for argument in (name, "vive_" + name)]
        owners = [source]
        if module != "driver":
            owners.append(std / "ambient_f64.vive")
        if module in ("samples", "coefficients"):
            owners.append(std / "ambient_f32.vive")
        grants = [word for owner in owners for word in ("--trust-foreign-module", owner)]
        if module == "coefficients":
            conversions = std / "native/float_to_int.vive"
            grants.extend(("--trust-asm-module", conversions, "--trust-foreign-module", conversions))
        subprocess.run([native, "export-many", source, out, *entries, *grants], check=True)
        for name in names:
            unit = out / ("vive_" + name + ".c")
            obj = unit.with_suffix(".o")
            subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-frounding-math", "-ffp-contract=on", "-I", runtime, "-include",
                            out / "swr_rematrix_vive.h", "-c", unit, "-o", obj], check=True)
            objects.append(obj)
    return objects
