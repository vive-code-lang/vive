"""Build FFmpeg's libsoxr controller. Only the optional FFmpeg adapter includes soxr.h."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from native_exports import export_sources

ROOTS = tuple("swr_soxr_" + name for name in
              ("create", "destroy", "process", "flush", "delay", "out_samples", "initial"))


def install(out, native, runtime, cc):
    source = HERE / "engine.vive"
    objects = []
    std = HERE.parents[3] / "core/std"
    casts = std / "native/float_to_int.vive"
    grants = ("--trust-foreign-module", source, "--trust-foreign-module", std / "ambient_f64.vive",
              "--trust-foreign-module", casts, "--trust-asm-module", casts)
    for generated in export_sources(native, out, [(source, ROOTS)], grants=grants):
        obj = generated.with_suffix(".o")
        subprocess.run([cc, "-O3", "-std=c11", "-fPIC", "-I", runtime, "-include",
                        HERE / "swr_soxr_vive.h", "-c", generated, "-o", obj], check=True)
        objects.append(obj)
    return objects
