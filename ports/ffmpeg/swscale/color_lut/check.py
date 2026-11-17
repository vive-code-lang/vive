"""Compare FFmpeg's color-management workers and public AVFrames with stock."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.graph.check import build_one


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link", "out"):
        parser.add_argument(f"--{name}", required=True, type=Path)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    results = []
    for name, build, link in (("stock", args.stock, None), ("vive", args.vive, args.link)):
        exe = args.out / name
        build_one(build, link, exe, args.cc, HERE / "compare.c")
        results.append(subprocess.check_output([exe]))
    if results[0] != results[1]:
        mismatch = next((i for i, (a, b) in enumerate(zip(*results)) if a != b), min(map(len, results)))
        raise SystemExit(f"first color-management difference at output byte {mismatch}")
    print(f"12 signed-pitch/in-place LUT runs, 4 static and split cubes, 12 tone curves, "
          f"35 route decisions and 4 public HDR frames matched ({len(results[0])} bytes)")


if __name__ == "__main__":
    main()
