"""Build checked CBS descriptor lookup and content ownership for both FFmpeg instances."""
import argparse
import os
from pathlib import Path

from cbs.instances import archive, format_name

HERE = Path(__file__).resolve().parent
ROOTS = ("cbs_content_matches", "cbs_content_release", "cbs_content_acquire")
FORMAT_ROOTS = tuple(map(format_name, ROOTS))


def library(link, compiler, cc, runtime):
    module = HERE / "content.vive"
    return archive(link, compiler, runtime, cc, HERE, "vive_cbs_content.h", ("cbs_content_adapter.h",),
                   "libvive_cbs_content.a", ((module, ROOTS, (module,)),))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    print(library(args.output.resolve(), args.core / ".lake/build/bin/nativeC", args.cc, args.core / "runtime"))
