"""Compare packets, decoded PCM, errors and floating status via libavcodec's public interface."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def observe(build, out):
    src = (build / "src").resolve()
    cfg = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
               if "=" in line and not line.startswith("#"))
    cpp = shlex.split(cfg["CPPFLAGS"].replace("$(SRC_PATH)", str(src)))
    libs = shlex.split(cfg["EXTRALIBS-avcodec"]) + shlex.split(cfg["EXTRALIBS-avutil"])
    subprocess.run([*shlex.split(cfg["CC"]), *cpp, *shlex.split(cfg["CFLAGS"]),
                    "-I", build, "-I", src, HERE / "check.c", build / "libavcodec/libavcodec.a",
                    build / "libswresample/libswresample.a", build / "libavutil/libavutil.a", *shlex.split(cfg["LDFLAGS"]), *libs, "-o", out],
                   check=True)
    return subprocess.check_output([out]).splitlines()


def compare(stock, candidate):
    if len(stock) != len(candidate):
        raise ValueError(("different event count", len(stock), len(candidate)))
    for a, b in zip(stock, candidate):
        if a != b:
            first = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
            raise ValueError(("first difference", a[:60], b[:60], first, a[first:first+24], b[first:first+24]))
    print(f"{len(candidate)} encoder and decoder events matched")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--candidate", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        compare(observe(args.stock.resolve(), Path(tmp) / "stock"),
                observe(args.candidate.resolve(), Path(tmp) / "candidate"))
