"""Build VVC reference-picture resampling geometry."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
REFS = ("vpr_window", "vpr_ratio")
INTER = ("vpr_position",)


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    name = "vive_vvc_resampling.h"
    copyfile(HERE / name, link / name)
    copyfile(HERE / "vvc_resampling_adapter.h", link / "vvc_resampling_adapter.h")
    return archive_exports(link, compiler, runtime, cc, name, "libvive_vvc_resampling.a",
                           ((HERE / "geometry.vive", REFS + INTER, ()),))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = cli.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
