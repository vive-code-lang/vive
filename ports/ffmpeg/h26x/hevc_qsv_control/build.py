"""Build the portable software callbacks of FFmpeg's HEVC Quick Sync encoder."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports

ROOTS = ("hevc_qsv_frame_control", "hevc_qsv_open")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_hevc_qsv_control.h", "qsv_control_adapter.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "control.vive"
    std = runtime.parent / "std"
    convert = std / "native/float_to_int.vive"
    return archive_exports(out, native, runtime, cc, "vive_hevc_qsv_control.h",
                           "libvive_hevc_qsv_control.a",
                           [(source, ROOTS, (source, std / "ambient_f64.vive", convert))],
                           asm_modules={source: (convert,)})


if __name__ == "__main__":
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    cli.add_argument("--cc", default="clang")
    args = cli.parse_args()
    library(args.output, args.core / ".lake/build/bin/nativeC", args.cc, args.core / "runtime")
