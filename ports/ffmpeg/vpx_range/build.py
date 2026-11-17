"""Compile the range decoder used by the VP5 through VP9 codec families."""
from pathlib import Path
from shutil import copyfile
import subprocess

from native_exports import export_sources

HERE = Path(__file__).resolve().parent
ROOTS = ("vpx_begin", "vpx_normalize", "vpx_symbol", "vpx_end")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vpx_checked.h", out / "vpx_checked.h")
    objects = []
    for c in export_sources(compiler, out, [(HERE / "range.vive", ROOTS)], value_roots=ROOTS):
        obj = c.with_suffix(".o")
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", runtime, "-c", c, "-o", obj], check=True)
        objects.append(obj)
    archive = out / "libvive_vpx_range.a"
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    return archive
