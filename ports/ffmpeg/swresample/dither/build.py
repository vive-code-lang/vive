"""Compile checked dither procedures for libswresample's archive."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from native_exports import export_sources

ROOTS = {"noise.vive": ("swr_dither_noise",),
         "init.vive": ("swr_dither_plan",),
         "shape.vive": ("swr_dither_shape",)}


def compile_exports(out, runtime, cc, sources):
    out.mkdir(parents=True, exist_ok=True)
    objects = []
    for source in sources:
        obj = out / source.with_suffix(".o").name
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-fno-math-errno",
                        "-frounding-math", "-ffp-contract=on",
                        "-I", runtime, "-c", source, "-o", obj], check=True)
        objects.append(obj)
    return objects


def install(out, native, runtime, cc):
    casts = HERE.parents[3] / "core/std/native/float_to_int.vive"
    sources = export_sources(native, out, [(HERE / module, roots) for module, roots in ROOTS.items()],
                             grants=("--trust-foreign-module", HERE / "ambient.vive",
                                     "--trust-foreign-module", HERE.parent / "ambient.vive",
                                     "--trust-foreign-module", casts, "--trust-asm-module", casts))
    return compile_exports(out, runtime, cc, sources)
