"""Build the checked FFmpeg resampling filter bank and rate planners."""
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOTS = {
    "plan": ("swr_bank_plan", "swr_bank_clock", "swr_bank_rows", "swr_bank_expand", "swr_bank_same"),
    "coefficients": ("swr_bank_build",),
}


def install(out, native, runtime, cc, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    objects = []
    for module, roots in ROOTS.items():
        source = HERE / (module + ".vive")
        pairs = [word for name in roots for word in (name, "vive_" + name)]
        grants = ["--trust-foreign-module", source, "--trust-foreign-module", HERE.parent / "ambient.vive"]
        if module == "coefficients":
            grants += ["--trust-foreign-module", HERE / "window.vive"]
        subprocess.run([native, "export-many", source, out, *pairs, *grants], check=True)
        for name in roots:
            c = out / ("vive_" + name + ".c")
            obj = c.with_suffix(".o")
            subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-fno-math-errno", "-fno-signed-zeros", *flags,
                            "-include", HERE / "swr_bank_vive.h", "-I", runtime,
                            "-c", c, "-o", obj], check=True)
            objects.append(obj)
    return objects
