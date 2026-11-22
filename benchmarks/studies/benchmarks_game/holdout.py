# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Time the two held-out executables against independent integer and bit-level results."""
import argparse
import csv
from pathlib import Path
import shutil
import statistics
import struct
import subprocess
import tempfile
import time

MASK = 2**64 - 1
TEXT = b"Dolphins play along the coast, in daylight."


def build(checkout, output):
    # Use the same I/O, trust declarations and std modules as the Game.
    package = Path(__file__).resolve().parents[3] / "examples/benchmarks-game"
    with tempfile.TemporaryDirectory(prefix="vive-holdout-") as tmp:
        src = Path(tmp)
        shutil.copyfile(Path(__file__).with_suffix(".vive"), src / "main.vive")
        shutil.copyfile(package / "io.vive", src / "io.vive")
        manifest = (package / "vive.toml").read_text().split("[bin]", 1)[0]
        (src / "vive.toml").write_text(manifest.replace('"benchmarks-game"', '"held-out"')
                                       + '[bin]\nprobe = "probe"\n')
        subprocess.run([checkout / "vive", "build", src, "--bin", "probe", "-o", output],
                       cwd=checkout, check=True)


def expected(mode, n):
    if mode < 5:
        return n * (n - 1) // 2 & MASK
    if mode == 5:
        def bits(x):
            return int.from_bytes(struct.pack(">d", x), "big")
        return sum(bits(i + n*(6-i)) + bits(i) + i + 9007 for i in range(4)) & MASK
    length = mode - 6
    total = 0
    for start in range(min(n, 16)):
        value = 1
        for j in range(length):
            if start + j >= len(TEXT):
                return None
            value = value * 17 + TEXT[start+j]
            if value > MASK:
                return None
        total += value * ((n+15-start)//16)
    return total & MASK


def compare(prior, current, output, short):
    languages = [("previous", prior), ("vive", current)]
    cases = [(name, i, 2**23 if short else 2**26) for i, name in enumerate(
        ["dense", "high-pairs", "scattered", "aligned", "mixed", "scatter-rows"])]
    cases += [(f"window-{width}", 6 + width, 2**24 if short else 2**26) for width in (7, 11, 14)]
    with output.open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(("workload", "iterations", "round", "language", "wall_s"))
        for name, mode, n in cases:
            answer = expected(mode, n)
            times = {label: [] for label, _ in languages}
            for r in range(6):
                for label, exe in (languages if r % 2 == 0 else reversed(languages)):
                    t = time.perf_counter()
                    out = subprocess.check_output([exe, str(mode), str(n)])
                    elapsed = time.perf_counter() - t
                    assert out == str(answer).encode(), (name, out, answer)
                    times[label].append(elapsed)
                    writer.writerow((name, n, r+1, label, elapsed))
            print(name, {k: round(statistics.median(v), 4) for k, v in times.items()}, flush=True)
    for _, exe in languages:
        for width in (0, 1, 15, 16, 23, 50):
            want = expected(6+width, 33)
            ran = subprocess.run([exe, str(6+width), "33"], capture_output=True)
            assert (ran.returncode, ran.stdout) == ((1, b"") if want is None else (0, str(want).encode()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    make = actions.add_parser("build", help="build the probe using a checkout's compiler and stdlib")
    make.add_argument("checkout", type=Path)
    make.add_argument("output", type=Path)
    run = actions.add_parser("compare", help="compare two previously built probes")
    run.add_argument("previous", type=Path)
    run.add_argument("current", type=Path)
    run.add_argument("csv", type=Path)
    run.add_argument("--short", action="store_true")
    args = parser.parse_args()
    if args.action == "build":
        build(args.checkout.resolve(), args.output.resolve())
    else:
        compare(args.previous.resolve(), args.current.resolve(), args.csv, args.short)
