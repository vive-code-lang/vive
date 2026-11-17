"""Compile registered HEVC hardware encoder parameter construction."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("hwe_parameters",)


def library(out, native, cc, runtime):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("vive_hw_encode_hevc.h", "hevc_encode_adapter.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "parameters.vive"
    return archive_exports(out, native, runtime, cc, "vive_hw_encode_hevc.h", "libvive_hw_encode_hevc.a",
                           ((source, ("hwe_chroma_format", *ROOTS), (source,)),))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
