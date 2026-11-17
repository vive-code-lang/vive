"""Check job assignment and unwind each slice pool construction step."""
import argparse
from pathlib import Path
import os
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def run(build, exe):
    src = (build / "src").resolve()
    avutil = build / "libavutil/libavutil.a"
    libs = [avutil]
    if "#define CONFIG_LIBVIVE_SLICETHREAD 1" in (build / "config.h").read_text():
        libs = [build.parent / "link/libvive_slicethread.a", avutil]
    line = next(x for x in (build / "ffbuild/config.mak").read_text().splitlines() if x.startswith("EXTRALIBS-avutil="))
    subprocess.run([os.environ.get("CC", "cc"), "-std=c17", "-O2", "-DHAVE_AV_CONFIG_H", "-I", build,
                    "-I", src, "-I", build.parent / "link", HERE / "check.c", *libs, "-L", build.parent / "link",
                    *shlex.split(line.split("=",1)[1]), "-o", exe], check=True)
    return subprocess.check_output([exe], text=True).splitlines()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("vive", type=Path)
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as stage:
        exe = Path(stage) / "check"
        expected = run(a.stock.resolve(), exe)
        found = run(a.vive.resolve(), exe)
        if expected != found:
            import difflib
            raise ValueError("\n".join(difflib.unified_diff(expected, found, "stock", "Surface")))
        print(f"{len(found)} slice pool batch and partial-initialization observations matched")
