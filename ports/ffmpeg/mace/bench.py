"""Measure full Clang-built FFmpeg decodes of the four original MACE FATE movies."""
import argparse
import json
from pathlib import Path
from statistics import median
import subprocess
import time

from check import CASES


def decode(command, expected, errors):
    with errors.open("ab") as log:
        start = time.monotonic_ns()
        child = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=log)
        data, _ = child.communicate()
        elapsed = time.monotonic_ns() - start
    if child.returncode or data != expected:
        raise RuntimeError(f"{command[0]} returned {child.returncode} and {len(data)} PCM bytes")
    return elapsed


def measure(build, samples, observed, out, blocks):
    out.mkdir(parents=True, exist_ok=True)
    result = {}
    for name, filename in CASES:
        movie = samples / "qt-surge-suite" / filename
        expected = (observed / "stock" / (name + "-file.pcm")).read_bytes()
        args = ["-nostdin", "-v", "error", "-bitexact", "-i", movie, "-map", "0:a:0",
                "-af", "aresample", "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"]
        commands = {arm: [build / arm / "ffmpeg", *args] for arm in ("stock", "vive")}
        instructions = {}
        for arm, command in commands.items():
            profile = out / (name + "-" + arm + ".callgrind")
            errors = out / (name + "-" + arm + ".err")
            decode(["valgrind", "--tool=callgrind", "--cache-sim=no", "--branch-sim=no",
                    "--callgrind-out-file=" + str(profile), *command], expected, errors)
            lines = profile.read_text().splitlines()
            assert "events: Ir" in lines
            instructions[arm] = int(next(line.split()[1] for line in lines if line.startswith("summary:")))
            decode(command, expected, errors)

        samples_ns, ratios = [], []
        for block in range(blocks):
            order = ("vive", "stock", "stock", "vive") if block % 2 else ("stock", "vive", "vive", "stock")
            timings = [(arm, decode(commands[arm], expected, out / (name + "-" + arm + ".err")))
                       for arm in order]
            samples_ns.append(timings)
            med = {arm: median(ns for kind, ns in timings if kind == arm) for arm in commands}
            ratios.append(med["vive"] / med["stock"])
        result[name] = {"pcm_bytes": len(expected), "instructions": instructions, "samples_ns": samples_ns,
                        "block_ratios": ratios, "median_paired_wall_ratio": median(ratios)}
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build", type=Path, required=True)
    p.add_argument("--samples", type=Path, required=True)
    p.add_argument("--observed", type=Path, required=True, help="outputs from check.py")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--blocks", type=int, default=12)
    a = p.parse_args()
    report = measure(a.build.resolve(), a.samples.resolve(), a.observed.resolve(), a.out.resolve(), a.blocks)
    (a.out / "timing.json").write_text(json.dumps(report, indent=2) + "\n")
