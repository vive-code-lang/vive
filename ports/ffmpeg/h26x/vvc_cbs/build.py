"""Build registered VVC coded-bitstream unit and parameter-set handling."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("vvcs_kind", "vvcs_unit", "vvcs_reset", "vvcs_free_unit")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_vvc_cbs.h"
    for name in (header, "cbs_vvc_units_adapter.h"):
        copyfile(HERE / name, link / name)
    units = HERE / "units.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_vvc_cbs.a",
                           ((units, ROOTS, (units,)),))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    print(library(args.output.resolve(), args.core / ".lake/build/bin/nativeC", args.cc, args.core / "runtime"))
