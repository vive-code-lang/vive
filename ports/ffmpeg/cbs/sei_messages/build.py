"""Build the shared AVC, HEVC and VVC coded-bitstream SEI message API."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("seim_lookup", "seim_payload_finalizer", "seim_append_row", "seim_release_list",
         "seim_add", "seim_find", "seim_delete")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_cbs_sei_messages.h"
    for filename in (header, "cbs_sei_messages_adapter.h"):
        copyfile(HERE / filename, link / filename)
    source = HERE / "messages.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_cbs_sei_messages.a",
                           ((source, ROOTS, (source,)),))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    cli.add_argument("--native-c", type=Path)
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = cli.parse_args()
    print(library(args.output.resolve(), args.native_c or args.core / ".lake/build/bin/nativeC",
                  args.cc, args.core / "runtime"))
