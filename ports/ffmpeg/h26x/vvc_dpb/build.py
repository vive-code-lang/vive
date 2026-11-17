"""Build VVC decoded-picture buffer admission, output ordering and bumping."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("vdp_ctb", "vdp_mark", "vdp_find", "vdp_new", "vdp_bump", "vdp_output")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_vvc_dpb.h"
    for name in (header, "vvc_dpb_adapter.h"):
        copyfile(HERE / name, link / name)
    entries, admission, output = (HERE / (n + ".vive") for n in ("entries", "admission", "output"))
    return archive_exports(link, compiler, runtime, cc, header, "libvive_vvc_dpb.a",
                           ((entries, ROOTS[:3], (entries,)), (admission, ROOTS[3:4], (entries, admission)),
                            (output, ROOTS[4:], (entries, output))))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = cli.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
