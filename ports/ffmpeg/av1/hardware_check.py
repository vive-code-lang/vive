"""Compare registered AV1 hardware callbacks against the upstream SDK descriptor."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess


def check(here, library, source, build, headers, native, runtime, out, cc):
    out.mkdir(parents=True, exist_ok=True)
    link = out / "link"
    archive = library(link, native, cc, runtime)
    backend = here.name
    file = Path(f"libavcodec/{backend}_av1.c")
    overlay = out / "source"
    (overlay / file.parent).mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source / file, overlay / file)
    subprocess.run(["git", "apply", "--include=" + str(file), here / "ffmpeg.patch"],
                   cwd=overlay, env=os.environ | {"GIT_CEILING_DIRECTORIES": str(out)}, check=True)
    flags = [cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", source,
             "-I", source / "libavcodec", "-I", headers, "-I", link]
    stock, checked = out / "original.o", out / "checked.o"
    subprocess.run([*flags, f"-Dff_av1_{backend}_hwaccel=oracle_av1_{backend}", "-c",
                    source / file, "-o", stock], check=True)
    subprocess.run([*flags, f"-DCONFIG_LIBVIVE_AV1_{backend.upper()}=1", "-c",
                    overlay / file, "-o", checked], check=True)
    program = out / "capture"
    subprocess.run([*flags, here / "check.c", stock, checked, archive, "-o", program], check=True)
    subprocess.run([program], check=True)


def main(here, library):
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("source", "build", "headers", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    core = here.parents[3] / "core"
    parser.add_argument("--native", type=Path, default=core / ".lake/build/bin/nativeC")
    parser.add_argument("--runtime", type=Path, default=core / "runtime")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    check(here, library, args.source.resolve(), args.build.resolve(), args.headers.resolve(), args.native.resolve(),
          args.runtime.resolve(), args.out.resolve(), args.cc)
