"""Compare public stream clock choices, including precision thresholds and emitted diagnostics."""
import argparse
from collections import Counter
from itertools import zip_longest
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link


def trace(build, output, objects=()):
    cmd = client_link(build)
    i = cmd.index("ffprobe_g")
    src = (build / "src").resolve()
    exe = output.with_suffix("")
    cmd[i:i + 1] = [exe, "-std=c17", "-Wno-deprecated-declarations",
                    "-I", build, "-I", src, "-I", src / "compat/stdbit", HERE / "timing_probe.c", *objects]
    subprocess.run(cmd, cwd=build, check=True)
    with output.open("wb") as dest:
        subprocess.run([exe], stdout=dest, check=True)


def check(stock, candidate, out, objects=()):
    out.mkdir(parents=True, exist_ok=True)
    original, selected = out / "stock-timing.txt", out / "surface-timing.txt"
    trace(stock, original)
    trace(stock if objects else candidate, selected, objects)
    counts = Counter()
    with original.open() as a, selected.open() as b:
        prev = ""
        for i, (left, right) in enumerate(zip_longest(a, b), start=1):
            if left != right:
                raise ValueError(f"line {i}, after {prev!r}\nstock {left!r}\nSurface {right!r}")
            counts[left.split()[0]] += 1
            prev = left.rstrip()
    print(", ".join(f"{count} {kind}" for kind, count in counts.items() if kind != "result") + " matched")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--object", type=Path, default=[], action="append")
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.out.resolve(),
          [p.resolve() for p in args.object])
