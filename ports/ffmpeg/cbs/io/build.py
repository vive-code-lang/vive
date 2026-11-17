"""Build the shared CBS context and fragment I/O for the codec and muxer."""
import argparse
import os
from pathlib import Path
from cbs.instances import archive

HERE = Path(__file__).resolve().parent
CONTEXT = ("cbs_io_open", "cbs_io_close", "cbs_io_flush")
INPUT = ("cbs_io_copy_padded", "cbs_io_read")
OUTPUT = ("cbs_io_write",)
READ_ONLY = CONTEXT + INPUT
ROOTS = READ_ONLY + OUTPUT


def library(link, compiler, cc, runtime):
    groups = []
    for module, roots in (("context", CONTEXT), ("input", INPUT), ("output", OUTPUT)):
        source = HERE / (module + ".vive")
        groups.append((source, roots, (source,)))
    return archive(link, compiler, runtime, cc, HERE, "vive_cbs_io.h",
                   ("cbs_context_adapter.h", "cbs_input_adapter.h", "cbs_output_adapter.h"),
                   "libvive_cbs_io.a", groups, format_roots=READ_ONLY)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    cli.add_argument("--native-c", type=Path)
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = cli.parse_args()
    print(library(args.output.resolve(), args.native_c or args.core / ".lake/build/bin/nativeC",
                  args.cc, args.core / "runtime"))
