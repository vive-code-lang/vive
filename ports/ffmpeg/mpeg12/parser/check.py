"""Compare the registered parser's packets, timestamps and codec metadata."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def trace(build, exe):
    config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line)
    libs = [build / name / (name + ".a") for name in ("libavcodec", "libavutil")]
    flags = shlex.split(" ".join(config[k] for k in ("LDFLAGS", "EXTRALIBS-avcodec", "EXTRALIBS-avutil")))
    subprocess.run(["clang", "-std=c11", "-O2", "-I", build, "-I", build / "src",
                    HERE / "check.c", *libs, *flags, "-o", exe], check=True)
    return subprocess.check_output([exe])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        a = trace(args.stock.resolve(), Path(directory) / "stock")
        b = trace(args.candidate.resolve(), Path(directory) / "candidate")
        if a != b:
            first = next((i for i, (s, c) in enumerate(zip(a, b)) if s != c), min(len(a), len(b)))
            raise SystemExit(f"public parser trace differs at byte {first} ({len(a)} and {len(b)} bytes)")
        print(f"384 registered parser histories matched ({len(a)} packet, timestamp and metadata bytes)")
