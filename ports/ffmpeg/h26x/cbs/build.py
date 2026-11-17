"""Build FFmpeg's shared AVC-family coded-bitstream services."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
GOLOMB = ("cbs_read_golomb", "cbs_write_golomb", "cbs_tail")
WIRE = ("cbs_zero_byte", "cbs_trim", "cbs_escape_unit", "cbs_slice_data")
FRAGMENT = ("cbs_add_units", "cbs_assemble")
ROOTS = GOLOMB + WIRE + FRAGMENT


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_h26x_cbs.h"
    for name in (header, "cbs_h26x_golomb_adapter.h", "cbs_h26x_slice_adapter.h", "cbs_h26x_fragment_adapter.h"):
        copyfile(HERE / name, link / name)
    golomb, wire, fragment = (HERE / (name + ".vive") for name in ("golomb", "wire", "fragment"))
    return archive_exports(link, compiler, runtime, cc, header, "libvive_h26x_cbs.a", (
        (golomb, GOLOMB, (golomb,)),
        (wire, WIRE, (wire,)),
        (fragment, FRAGMENT, (wire, fragment)),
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
