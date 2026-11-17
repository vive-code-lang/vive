"""Build the shared Quick Sync rate-control policy."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports

ROOTS = ("qsv_rate_control",)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_qsv_rate.h", "rate_adapter.h"):
        copyfile(HERE / name, out / name)
    return archive_exports(out, native, runtime, cc, "vive_qsv_rate.h", "libvive_qsv_rate.a",
                           [(HERE / "select.vive", ROOTS, ())])


if __name__ == "__main__":
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    cli.add_argument("--cc", default="clang")
    args = cli.parse_args()
    library(args.output, args.core / ".lake/build/bin/nativeC", args.cc, args.core / "runtime")
