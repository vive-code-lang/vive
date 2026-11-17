"""Build the checked dts2pts roots and install their FFmpeg services."""
import argparse
from pathlib import Path
from shutil import copyfile
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from upstream.build import prepare
ROOTS = ("tr_receive", "tr_reset")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    source = HERE / "filter.vive"
    grants = tuple(HERE / (name + ".vive") for name in ("filter", "h264", "hevc", "order"))
    groups = [(source, ROOTS, grants), (HERE / "order.vive", ("tr_unwrap",), ())]
    return archive_exports(out, native, runtime, cc, "vive_dts2pts.h",
                           "libvive_dts2pts.a", groups)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--mode", choices=("stock", "vive"), required=True)
    parser.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("-j", "--jobs", type=int)
    args = parser.parse_args()
    out, core = args.out.resolve(), args.core.resolve()
    out.mkdir(exist_ok=True, parents=True)
    source, build = out / ("src-" + args.mode), out / args.mode
    prepare(source, args.archive)
    build.mkdir(exist_ok=True)
    flags = ["--disable-all", "--enable-avcodec", "--enable-avutil", "--disable-everything",
             "--disable-autodetect", "--disable-x86asm", "--disable-doc", "--disable-debug",
             "--enable-bsf=dts2pts", "--cc=" + args.cc]
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(out))
    if args.mode == "vive":
        link = out / "link"
        library(link, core / ".lake/build/bin/nativeC", args.cc, core / "runtime")
        patch = HERE / "ffmpeg.patch"
        reverse = subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=source,
                                 env=env, capture_output=True)
        if reverse.returncode:
            subprocess.run(["git", "apply", patch], cwd=source, env=env, check=True)
        flags.extend(["--enable-libvive-dts2pts", "--extra-cflags=-I" + str(link),
                      "--extra-ldflags=-L" + str(link)])
    subprocess.run([source / "configure", *flags], cwd=build, check=True)
    jobs = ["-j" + str(args.jobs)] if args.jobs is not None else []
    subprocess.run(["make", *jobs, "libavcodec/libavcodec.a", "libavutil/libavutil.a"],
                   cwd=build, check=True)
