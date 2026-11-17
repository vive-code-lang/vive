"""Compare ownership, wakeups and setup against an independently compiled FFmpeg."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def run(build, stage):
    src = (build / "src").resolve()
    flags = [os.environ.get("CC", "cc"), "-std=c17", "-O2", "-Wno-switch", "-DHAVE_AV_CONFIG_H",
             "-Dff_get_buffer=tf_test_buffer", "-I", build, "-I", src, "-I", src / "libavcodec"]
    config = (build / "config.h").read_text()
    feature = "#define CONFIG_LIBVIVE_THREADFRAME 1" in config
    if feature:
        flags += ["-I", build.parent / "link"]
    objects = []
    for i, source in enumerate((HERE / "check.c", src / "libavcodec/utils.c")):
        obj = stage / f"check{i}.o"
        subprocess.run([*flags, "-c", source, "-o", obj], check=True)
        objects.append(obj)
    libs = [build / "libavcodec/libavcodec.a"]
    if feature:
        libs.append(build.parent / "link/libvive_threadframe.a")
    libs.append(build / "libavutil/libavutil.a")
    config_vars = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                       if line.startswith(("EXTRALIBS-avcodec=", "EXTRALIBS-avutil=")))
    deps = shlex.split(" ".join(config_vars.values()))
    executable = stage / "thread-check"
    subprocess.run([flags[0], *objects, *libs, "-L", build.parent / "link", *deps, "-o", executable], check=True)
    return subprocess.check_output([executable], text=True).splitlines()


def compare(stock, vive):
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        expected = run(stock, stage)
        actual = run(vive, stage)
    if expected != actual:
        import difflib
        raise ValueError("\n".join(difflib.unified_diff(expected, actual, "stock", "Surface")))
    print(f"{len(actual)} frame ownership, buffer, setup and waiter observations matched")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    args = parser.parse_args()
    compare(args.stock.resolve(), args.vive.resolve())
