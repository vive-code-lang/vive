"""Build the Surface HEVC coded-bitstream callbacks."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("hevc_cbs_form", "hevc_cbs_unit", "hevc_cbs_discard", "hevc_cbs_cleanup")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_hevc_cbs.h"
    for name in (header, "hevc_cbs_unit_adapter.h"):
        copyfile(HERE / name, link / name)
    source = HERE / "units.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_hevc_cbs.a", ((source, ROOTS, (source,)),))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = cli.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
