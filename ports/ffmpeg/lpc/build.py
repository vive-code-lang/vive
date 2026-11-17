"""Build the common coefficient service for registered libavcodec encoders."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOTS = {"analysis.vive": ("ff_lpc_fit",),
         "dsp.vive": ("ff_lpc_callback_window", "ff_lpc_callback_correlate"),
         "reflection.vive": ("ff_lpc_ref_i32", "ff_lpc_ref_f32")}


def library(out, compiler, cc, runtime, *, cflags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_lpc.h", "vive_lpc_adapter.h", "lpc_arithmetic.h", "lpc_rounding.h"):
        shutil.copyfile(HERE / name, out / name)
    objects = []
    for module, roots in ROOTS.items():
        symbols = [word for root in roots for word in (root, "vive_" + root)]
        grants = ["--trust-foreign-module", HERE / "lpc_math.vive",
                  "--trust-asm-module", HERE / "lpc_rvv.vive"]
        if module == "reflection.vive":
            grants.extend(("--trust-foreign-module", HERE / module))
        subprocess.run([compiler, "export-many", HERE / module, out, *symbols, *grants], check=True)
        for root in roots:
            generated = out / ("vive_" + root + ".c")
            obj = generated.with_suffix(".o")
            subprocess.run([cc, "-O3", "-std=c11", "-fPIC", "-fno-math-errno", "-fno-signed-zeros", *cflags,
                            "-I", runtime, "-include", HERE / "vive_lpc.h",
                            "-c", generated, "-o", obj], check=True)
            objects.append(obj)
    archive = out / "libvive_lpc.a"
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    return archive


if __name__ == "__main__":
    sys.path.insert(0, str(HERE.parent))
    from bsf.annexb_build import registered
    from upstream.packages.lpc import package

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("stock", "vive"))
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--core", type=Path, default=HERE.parents[2] / "core")
    parser.add_argument("--native", type=Path)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("-j", dest="jobs", type=int, default=os.cpu_count())
    parser.set_defaults(local_exports=False)
    args = parser.parse_args()

    def install(link, core, compiler, cc, flags, local):
        return library(link, compiler, cc, core / "runtime", cflags=flags)

    registered(args, HERE, package.native_options, install, version3=False)
