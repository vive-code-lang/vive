"""Build the checked fixed-width CBS operations and trace-line renderer."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
FIELDS = ("cbs_scalar_read", "cbs_scalar_write")
TRACE = ("cbs_trace_name", "cbs_trace_bits")
ROOTS = FIELDS + TRACE


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_cbs_primitives.h"
    for name in (header, "cbs_primitives_adapter.h"):
        copyfile(HERE / name, link / name)
    return archive_exports(link, compiler, runtime, cc, header, "libvive_cbs_primitives.a",
                           ((HERE / "fields.vive", FIELDS, ()), (HERE / "trace.vive", TRACE, ())))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    cli.add_argument("--native-c", type=Path)
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = cli.parse_args()
    print(library(args.output.resolve(), args.native_c or args.core / ".lake/build/bin/nativeC",
                  args.cc, args.core / "runtime"))
