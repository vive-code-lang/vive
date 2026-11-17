"""Build the VVC coded-bitstream picture parameter set."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("vv_pps",)


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_vvc_cbs_pps.h"
    for name in (header, "vvc_pps_members.inc", "vvc_pps_adapter.h"):
        copyfile(HERE / name, link / name)
    shared = HERE.parent / "cbs"
    for name in ("syntax_field.h", "syntax_member.h", "syntax_record.h"):
        copyfile(shared / name, link / name)
    return archive_exports(link, compiler, runtime, cc, header, "libvive_vvc_cbs_pps.a",
                           ((HERE / "pps.vive", ROOTS, (HERE / "pps.vive", HERE / "geometry.vive", HERE / "fields.vive")),
                            (shared / "parameter_math.vive", ("vvc_ctu_extent",), ())))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
