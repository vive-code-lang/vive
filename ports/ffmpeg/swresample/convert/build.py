"""Compile the checked audio conversion kernels and ambient FP primitives."""
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
MODULES = {
    "convert.vive": ("swr_convert_setup", "swr_convert_plane"),
    "frame.vive": ("swr_convert_frame",),
}
ROOTS = tuple(name for roots in MODULES.values() for name in roots)


def install(out, native, runtime, cc):
    out.mkdir(parents=True, exist_ok=True)
    for filename, roots in MODULES.items():
        module = HERE / filename
        grants = ["--trust-foreign-module", module]
        if filename == "convert.vive":
            std = HERE.parents[3] / "core/std"
            conversions = std / "native/float_to_int.vive"
            grants += ["--trust-asm-module", module, "--trust-asm-module", conversions]
            for shared in (std / "ambient_f32.vive", std / "ambient_f64.vive", conversions):
                grants += ["--trust-foreign-module", shared]
        entries = [name for proc in roots for name in (proc, "vive_" + proc)]
        subprocess.run([native, "export-many", module, out, *entries, *grants], check=True)
    objects = []
    for source in [*(out / ("vive_" + name + ".c") for name in ROOTS), HERE / "ambient.c"]:
        obj = out / (source.stem + ".o")
        subprocess.run([cc, "-O2", "-std=c11", "-fPIC", "-fno-fast-math", "-frounding-math",
                        "-I", runtime, "-c", source, "-o", obj], check=True)
        objects.append(obj)
    return objects
