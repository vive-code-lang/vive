"""Build the checked public AVFrame configuration and conversion entry points."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from native_exports import export_sources

ROOTS = ("swr_frame_config", "swr_frame_convert")


def install(out, native, runtime, cc):
    source = HERE / "frame.vive"
    objects = []
    for generated in export_sources(native, out, [(source, ROOTS)],
                                    grants=("--trust-foreign-module", source)):
        obj = generated.with_suffix(".o")
        subprocess.run([cc, "-O3", "-std=c11", "-fPIC", "-I", runtime, "-include",
                        HERE / "swr_frame_vive.h", "-c", generated, "-o", obj], check=True)
        objects.append(obj)
    return objects
