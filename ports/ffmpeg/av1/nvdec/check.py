"""Compare FFmpeg's registered NVDEC callbacks with an SDK parameter capture."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from av1.nvdec.build import library


def check(source, build, headers, native, runtime, out, cc):
    out.mkdir(parents=True, exist_ok=True)
    link = out / "link"
    archive = library(link, native, cc, runtime)
    file = Path("libavcodec/nvdec_av1.c")
    overlay = out / "source"
    (overlay / file.parent).mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source / file, overlay / file)
    subprocess.run(["git", "apply", "--include=" + str(file), HERE / "ffmpeg.patch"],
                   cwd=overlay, env=os.environ | {"GIT_CEILING_DIRECTORIES": str(out)}, check=True)
    flags = [cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", source,
             "-I", source / "libavcodec", "-I", headers, "-I", link]
    stock, checked = out / "original.o", out / "checked.o"
    subprocess.run([*flags, "-Dff_av1_nvdec_hwaccel=oracle_av1_nvdec", "-c",
                    source / file, "-o", stock], check=True)
    subprocess.run([*flags, "-DCONFIG_LIBVIVE_AV1_NVDEC=1", "-c",
                    overlay / file, "-o", checked], check=True)
    program = out / "capture"
    subprocess.run([*flags, HERE / "check.c", stock, checked, archive, "-o", program], check=True)
    subprocess.run([program], check=True)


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
