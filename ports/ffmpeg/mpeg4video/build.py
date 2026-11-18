"""Build the Surface workers for the MPEG-4 Part 2 video codec."""
from pathlib import Path
import shutil
import subprocess

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
COMMON = ("mp4v_prefix", "mp4v_scale_table", "mp4v_clean_ranges")
LOCAL = {"parser": ("mp4v_parser",), "motion": ("mp4v_direct",)}


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for p in HERE.glob("vive_mp4v*.h"):
        shutil.copyfile(p, out / p.name)
    for name in ("vive_core.h", "allocation.h"):
        shutil.copyfile(runtime / name, out / name)
    for part, roots in LOCAL.items():
        source = HERE / (part + ".vive")
        args = [word for proc in roots for word in (proc, "vive_" + proc)]
        with (out / f"vive_mp4v_{part}_local.h").open("wb") as header:
            header.write(b'#include "vive_core.h"\n')
            subprocess.run([compiler, "export-local", "--host-prototypes", source, *args,
                            "--trust-foreign-module", source], stdout=header, check=True)
    return archive_exports(out, compiler, runtime, cc, "vive_mp4v.h", "libvive_mp4v.a",
                           [(HERE / "common.vive", COMMON, ())])
