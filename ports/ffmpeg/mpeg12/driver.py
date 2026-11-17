"""Compile a native libavcodec test against two configured builds and compare its trace."""
from pathlib import Path
import argparse
import shlex
import subprocess
import tempfile


def trace(source, build, exe, args=()):
    options = dict(l.split("=", 1) for l in (build / "ffbuild/config.mak").read_text().splitlines() if "=" in l)
    archives = [build / lib / (lib + ".a") for lib in ("libavcodec", "libavutil")]
    src = (build / "src").resolve()
    cpp = shlex.split(options["CPPFLAGS"].replace("$(SRC_PATH)", str(src)))
    includes = [f for f in shlex.split(options["CFLAGS"]) if f.startswith("-I")]
    flags = shlex.split(" ".join(options[k] for k in ("LDFLAGS", "EXTRALIBS-avcodec", "EXTRALIBS-avutil")))
    subprocess.run(["clang", "-std=c11", "-O2", *cpp, *includes, "-I", build, "-I", src,
                    source, *archives, *flags, "-o", exe], check=True)
    return subprocess.check_output([exe, *args])


def compare(source, stock, candidate, args=()):
    with tempfile.TemporaryDirectory() as directory:
        a = trace(source, stock.resolve(), Path(directory) / "stock", args)
        b = trace(source, candidate.resolve(), Path(directory) / "candidate", args)
        if a != b:
            first = next((i for i, (s, c) in enumerate(zip(a, b)) if s != c), min(len(a), len(b)))
            raise SystemExit(f"{source.name}: first difference at byte {first} ({len(a)} vs {len(b)} bytes)")
        return len(a)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "stock", "candidate"):
        p.add_argument(arg, type=Path)
    args = p.parse_args()
    print(f"{compare(args.source, args.stock, args.candidate)} native trace bytes matched")
