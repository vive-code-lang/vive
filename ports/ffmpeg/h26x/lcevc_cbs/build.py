"""Build FFmpeg's checked LCEVC coded-bitstream registration and block ownership."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
LVCC = ("lcbs_split_fragment",)
UNIT = ("lcbs_read_unit", "lcbs_write_unit")
BLOCK = ("lcbs_descriptor", "lcbs_finalizer", "lcbs_release_refs", "lcbs_insert_row", "lcbs_free_list",
         "lcbs_add_block", "lcbs_find_block", "lcbs_delete_blocks")
ROOTS = LVCC + UNIT + BLOCK


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_lcevc_cbs.h"
    for name in (header, "lcevc_cbs_unit_adapter.h", "lcevc_cbs_blocks_adapter.h"):
        copyfile(HERE / name, link / name)
    lvcc, units, blocks = (HERE / (name + ".vive") for name in ("lvcc", "units", "blocks"))
    return archive_exports(link, compiler, runtime, cc, header, "libvive_lcevc_cbs.a", (
        (lvcc, LVCC, (lvcc,)),
        (units, UNIT, (units,)),
        (blocks, BLOCK, (blocks, units)),
    ))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    cli.add_argument("--native-c", type=Path)
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = cli.parse_args()
    print(library(args.output.resolve(), args.native_c or args.core / ".lake/build/bin/nativeC",
                  args.cc, args.core / "runtime"))
