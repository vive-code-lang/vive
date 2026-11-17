"""Build the checked stream controller for the libswresample static archive."""
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOTS = {
    "setup": ("swr_stream_init",),
    "lifetime": ("swr_stream_clear", "swr_stream_free", "swr_stream_options", "swr_stream_map",
                 "swr_stream_check_layout"),
    "planes": ("swr_stream_reserve", "swr_stream_unfill"),
    "time": ("swr_stream_delay", "swr_stream_limit", "swr_stream_set_compensation", "swr_stream_next_pts"),
    "refill": ("swr_stream_refill",),
    "pipeline": ("swr_stream_pipeline",),
    "convert": ("swr_stream_convert", "swr_stream_drop", "swr_stream_silence"),
}


def install(out, native, runtime, cc):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        shutil.copyfile(header, out / header.name)
    objects = []
    for module, roots in ROOTS.items():
        source = HERE / (module + ".vive")
        args = [arg for name in roots for arg in (name, "vive_" + name)]
        imports = {"convert": ("audio", "planes"), "refill": ("audio", "planes"),
                   "pipeline": ("audio", "planes"), "setup": ("lifetime",)}
        declared = (source, *(HERE / (name + ".vive") for name in imports.get(module, ())))
        if module in ('setup', 'time'):
            std = HERE.parents[3] / 'core/std'
            declared += (std / 'ambient_f32.vive', std / 'ambient_f64.vive')
        grants = [arg for path in declared for arg in ("--trust-foreign-module", path)]
        if module == 'time':
            casts = std / 'native/float_to_int.vive'
            grants += ['--trust-asm-module', casts, '--trust-foreign-module', casts]
        subprocess.run([native, "export-many", source, out, *args, *grants], check=True)
        for name in roots:
            unit = out / ("vive_" + name + ".c")
            obj = unit.with_suffix(".o")
            subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", runtime, "-c", unit, "-o", obj],
                           check=True)
            objects.append(obj)
    return objects
