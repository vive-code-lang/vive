"""Build VVC CTU reference-row dependencies and their scheduler registration."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
CTU = ("vcrw_collect",)
THREAD = ("vcrw_schedule",)


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_vvc_reference_rows.h"
    for name in (header, "vvc_rows_ctu_adapter.h", "vvc_rows_thread_adapter.h"):
        copyfile(HERE / name, link / name)
    projection, collect, listeners = (HERE / (n + ".vive") for n in ("projection", "collect", "listeners"))
    return archive_exports(link, compiler, runtime, cc, header, "libvive_vvc_reference_rows.a",
                           ((projection, ("vcrw_unscaled", "vcrw_component"), ()),
                            (collect, CTU, (collect,)), (listeners, THREAD, (listeners,))))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = cli.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
