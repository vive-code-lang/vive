"""Build the checked lifecycle for FFmpeg's optional LCEVC decoder library."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
FRAME = ("lcr_process",)
OWNERS = ("lcr_alloc", "lcr_release", "lcr_unref_frame", "lcr_parse")
ROOTS = FRAME + OWNERS


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_lcevc_runtime.h"
    for name in (header, "lcevc_runtime_picture_adapter.h", "lcevc_runtime_ownership_adapter.h"):
        copyfile(HERE / name, link / name)
    picture, owners = HERE / "picture.vive", HERE / "ownership.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_lcevc_runtime.a", (
        (picture, ("lcr_picture_size", *FRAME), (picture,)), (owners, OWNERS, (owners, picture)),
    ))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    print(library(args.output.resolve(), args.core / ".lake/build/bin/nativeC", args.cc, args.core / "runtime"))
