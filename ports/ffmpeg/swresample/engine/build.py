"""Export FFmpeg's checked multi-plane resampling controller."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from native_exports import export_sources

CONTROLLERS = ("swr_engine_process", "swr_engine_compensate", "swr_engine_head", "swr_engine_flush")
ROOTS = (*CONTROLLERS, "swr_engine_copy")


def install(out, native, runtime, cc):
    out.mkdir(exist_ok=True, parents=True)
    source = HERE / "control.vive"
    copies = HERE.parents[3] / "core/std/byte_copy.vive"
    groups = [(source, CONTROLLERS), (copies, ("swr_engine_copy",))]
    generated = export_sources(native, out, groups, procedures={"swr_engine_copy": "byte_copy_into"},
                               grants=("--trust-foreign-module", source))
    objects = []
    for unit in generated:
        obj = unit.with_suffix(".o")
        subprocess.run([cc, "-O3", "-std=c11", "-fPIC", "-I", runtime, "-include", HERE / "api.h",
                        "-c", unit, "-o", obj], check=True)
        objects.append(obj)
    return objects
