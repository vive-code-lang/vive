"""Compare the registered AV1 Vulkan callbacks using Khronos' ABI and driver-call capture."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from av1.vulkan.build import library


def check(source, build, headers, native, runtime, out, cc):
    out.mkdir(parents=True, exist_ok=True)
    link = out / "link"
    archive = library(link, native, cc, runtime)
    unit = Path("libavcodec/vulkan_av1.c")
    overlay = out / "source"
    (overlay / unit.parent).mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source / unit, overlay / unit)
    subprocess.run(["git", "apply", "--include=" + str(unit), HERE / "ffmpeg.patch"],
                   cwd=overlay, env=os.environ | {"GIT_CEILING_DIRECTORIES": str(out)}, check=True)
    flags = [cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", source,
             "-I", source / "libavcodec", "-I", headers, "-I", link]
    captures = []
    for mode, src in (("stock", source), ("checked", overlay)):
        program = out / (mode + "-capture")
        options = ["-DCONFIG_LIBVIVE_AV1_VULKAN=1"] if mode == "checked" else []
        libs = [archive] if mode == "checked" else []
        subprocess.run([*flags, *options, f'-DVIVE_VK_IMPLEMENTATION="{src / unit}"',
                        HERE / "check.c", *libs, "-o", program], check=True)
        captures.append(subprocess.check_output([program]))
    if not captures[0] or captures[0] != captures[1]:
        raise ValueError("AV1 Vulkan picture descriptors, helper calls, or submission results differ")
    subprocess.run([out / "checked-capture", "full-tile-table"], check=True)
    print(f"56 registered AV1 Vulkan callback histories matched ({len(captures[0])} captured bytes); full table refused")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("source", "build", "headers", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    core = PORT.parents[1] / "core"
    parser.add_argument("--native", type=Path, default=core / ".lake/build/bin/nativeC")
    parser.add_argument("--runtime", type=Path, default=core / "runtime")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    check(args.source.resolve(), args.build.resolve(), args.headers.resolve(), args.native.resolve(),
          args.runtime.resolve(), args.out.resolve(), args.cc)
