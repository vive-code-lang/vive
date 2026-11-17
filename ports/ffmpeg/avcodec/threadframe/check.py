"""Compare thread progress, multi-frame decoder output, and teardown with stock FFmpeg."""
import argparse
import difflib
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def run(build, stage):
    src = (build / "src").resolve()
    flags = [os.environ.get("CC", "cc"), "-std=c17", "-O2", "-Wno-switch", "-DHAVE_AV_CONFIG_H",
             "-I", build, "-I", src, "-I", src / "libavcodec"]
    config = (build / "config.h").read_text()
    libs = [build / "libavcodec/libavcodec.a"]
    if "#define CONFIG_LIBVIVE_THREADFRAME 1" in config:
        flags += ["-I", build.parent / "link"]
        libs.append(build.parent / "link/libvive_threadframe.a")
    libs.append(build / "libavutil/libavutil.a")
    config_vars = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                       if line.startswith(("EXTRALIBS-avcodec=", "EXTRALIBS-avutil=")))
    libs.extend(["-L", build.parent / "link", *shlex.split(" ".join(config_vars.values()))])
    drivers = {"frame": ["-Dff_get_buffer=tf_test_buffer", HERE / "check.c", src / "libavcodec/utils.c"]}
    if "#define HAVE_THREADS 1" in config:
        drivers["scheduler"] = [HERE / "scheduler_check.c"]
    results = {}
    for name, sources in drivers.items():
        exe = stage / name
        subprocess.run([*flags, *sources, *libs, "-o", exe], check=True)
        results[name] = subprocess.check_output([exe], text=True).splitlines()
    return results


def compare(stock, vive):
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        expected = run(stock, stage)
        actual = run(vive, stage)
    for name, lines in expected.items():
        if lines != actual[name]:
            raise ValueError("\n".join(difflib.unified_diff(lines, actual[name], "stock", "Surface")))
        print(f"{len(lines)} {name} observations matched")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    args = parser.parse_args()
    compare(args.stock.resolve(), args.vive.resolve())
