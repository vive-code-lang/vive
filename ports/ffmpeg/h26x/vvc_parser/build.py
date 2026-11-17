"""Build the checked libavcodec VVC parser and its access-unit detector."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("vvc_frame_end", "vvc_parser_open", "vvc_parser_close", "vvc_parser")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_vvc_parser.h"
    for name in (header, "vvc_parser_adapter.h"):
        copyfile(HERE / name, link / name)
    parser = HERE / "parser.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_vvc_parser.a", (
        (HERE / "framing.vive", ROOTS[:1], ()),
        (parser, ROOTS[1:], (parser, HERE / "picture.vive")),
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
