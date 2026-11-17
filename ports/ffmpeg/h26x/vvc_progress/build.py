"""Build VVC frame-progress and listener delivery."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("vpg_alloc", "vpg_free", "vpg_add", "vpg_report", "vpg_finish")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_vvc_progress.h"
    for name in (header, "vvc_progress_adapter.h"):
        copyfile(HERE / name, link / name)
    source = HERE / "progress.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_vvc_progress.a",
                           ((source, (*ROOTS, "vpg_past"), (source,)),))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    print(library(args.output.resolve(), args.core / ".lake/build/bin/nativeC", args.cc, args.core / "runtime"))
