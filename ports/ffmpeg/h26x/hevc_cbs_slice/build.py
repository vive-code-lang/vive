"""Build the checked HEVC coded-bitstream slice syntax."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("hevc_cbs_slice_grid", "hevc_cbs_slice_parameters", "hevc_cbs_slice_segment")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_hevc_cbs_slice.h"
    for name in (header, "hevc_cbs_slice_adapter.h", "hevc_cbs_slice_template.h"):
        copyfile(HERE / name, link / name)
    copyfile(HERE / "members.inc", link / "hevc_cbs_slice_members.inc")
    state, fields, main = (HERE / (n + ".vive") for n in ("state", "fields", "slice"))
    return archive_exports(link, compiler, runtime, cc, header, "libvive_hevc_cbs_slice.a", (
        (state, ROOTS[:1], ()), (main, ROOTS[1:], (state, fields)),
    ))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = cli.parse_args()
    print(library(args.output.resolve(), args.core / ".lake/build/bin/nativeC", args.cc, args.core / "runtime"))
