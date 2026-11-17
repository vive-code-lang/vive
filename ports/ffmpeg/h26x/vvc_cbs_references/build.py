"""Build VVC coded-bitstream reference list and weighted prediction syntax."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("vvr_struct", "vvr_lists", "vvr_weights")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_vvc_cbs_references.h"
    for name in (header, "vvc_ref_members.inc", "vvc_ref_adapter.h"):
        copyfile(HERE / name, link / name)
    for name in ("syntax_field.h", "syntax_member.h", "syntax_record.h"):
        copyfile(HERE.parent / "cbs" / name, link / name)
    fields, refs, weights = (HERE / (name + ".vive") for name in ("fields", "references", "weights"))
    return archive_exports(link, compiler, runtime, cc, header, "libvive_vvc_cbs_references.a",
                           ((fields, ("vvr_bits",), ()), (refs, ROOTS[:2], (refs, fields)),
                            (weights, ROOTS[2:], (fields,))))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = cli.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
