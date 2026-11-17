"""Build FFmpeg's registered LCEVC parser with Surface framing and metadata."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("lcevc_frame_end", "lcevc_metadata", "lcevc_parser")
FLAGS = ("--enable-parser=lcevc",)


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_lcevc_parser.h"
    for name in (header, "lcevc_parser_adapter.h"):
        copyfile(HERE / name, link / name)
    groups = []
    for name, root in zip(("framing", "metadata", "parser"), ROOTS):
        module = HERE / (name + ".vive")
        groups.append((module, (root,), () if name == "framing" else (module,)))
    return archive_exports(link, compiler, runtime, cc, header, "libvive_lcevc_parser.a", groups)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    cli.add_argument("--native-c", type=Path)
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = cli.parse_args()
    print(library(args.output.resolve(), args.native_c or args.core / ".lake/build/bin/nativeC",
                  args.cc, args.core / "runtime"))
