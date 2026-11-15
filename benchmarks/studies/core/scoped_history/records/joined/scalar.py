"""Time matched checked scalar workers with ordinary calls or one pthread."""
import argparse
from contextlib import nullcontext
from functools import cache
import json
import os
from pathlib import Path
import platform
import random
from statistics import median
import subprocess
import sys
import tempfile
import time
import zlib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
sys.path.insert(0, str(ROOT))
from benchmarks.measure import median_interval

ARMS = ("serial", "joined")
SEEDS = (0x12345678, 0x91ABCDEF)
SIZES = (0, 1024, 2048, 4096, 8192, 12288, 14336, 16384, 18432, 20480, 22528, 24576, 32768, 49152, 65536, 131072)
SHAPES = [(n, n) for n in SIZES] + [(2048, 32768), (32768, 2048), (0, 65536), (65536, 0)]


def invoke(args, **kwargs):
    return subprocess.run(args, check=True, text=True, **kwargs)


def build(target, native, cc):
    flags = [cc, "-O2", "-std=c11", "-pthread", "-I", ROOT / "core/runtime"]
    clocks = {}
    for arm in ARMS:
        c = target / (arm + ".c")
        t = time.perf_counter_ns()
        with c.open("w") as generated:
            invoke([native, "export", HERE / "scalar.vive", arm, "vive_" + arm], stdout=generated)
        exported = time.perf_counter_ns()
        invoke([*flags, "-c", c, "-o", target / (arm + ".o")])
        clocks[arm] = dict(core_export_ns=exported - t, c_compile_ns=time.perf_counter_ns() - exported)
        invoke([*flags, "-Dpthread_create=observe_create", "-Dpthread_join=observe_join",
                "-c", c, "-o", target / (arm + "-audit.o")])
    for suffix in ("", "-audit"):
        objects = [target / (arm + suffix + ".o") for arm in ARMS]
        invoke([*flags, *(["-DAUDIT"] if suffix else []), HERE / "scalar_time.c",
                *objects, "-o", target / ("clock" + suffix)])
    return clocks


@cache
def expect(n, seed):
    # zlib publishes final-XOR CRCs; Core carries the pre-XOR state.
    return zlib.crc32(bytes(n), seed ^ 0xffffffff) ^ 0xffffffff


def schedule(blocks, seed):
    rng = random.Random(seed)
    rows = []
    for block in range(blocks):
        shapes = SHAPES.copy()
        rng.shuffle(shapes)
        for nl, nr in shapes:
            arms = list(ARMS)
            rng.shuffle(arms)
            reps = max(8, min(512, 524288 // max(nl + nr, 1)))
            rows.extend((block, arm, nl, nr, reps) for arm in arms)
    return rows


def single_workers(blocks, seed):
    rng = random.Random(seed)
    rows = []
    for block in range(blocks):
        sizes = list(SIZES)
        rng.shuffle(sizes)
        rows.extend((block, "serial", n, 0, max(8, min(512, 262144 // max(n, 1)))) for n in sizes)
    return rows


def observe(executable, rows, audit=False):
    stdin = "".join(f"{ARMS.index(arm)} {nl} {nr} {SEEDS[0]} {SEEDS[1]} {reps}\n"
                    for _, arm, nl, nr, reps in rows)
    lines = invoke([executable], input=stdin, stdout=subprocess.PIPE).stdout.splitlines()
    data = []
    for (block, arm, nl, nr, reps), line in zip(rows, lines, strict=True):
        ns, digest, last_left, last_right, *events = map(int, line.split())
        values = [(expect(nl, SEEDS[0] + i), expect(nr, SEEDS[1] - i)) for i in range(4)]
        last = values[(reps - 1) % 4]
        expected_digest = sum((31*l+r) * ((reps+3-i)//4) for i, (l,r) in enumerate(values))
        if (last_left, last_right) != last or digest != expected_digest % (1 << 64):
            raise ValueError((arm, nl, nr, reps, last, line))
        if audit and events != [reps * ARMS.index(arm)] * 3:
            raise ValueError((arm, nl, nr, events))
        data.append(dict(block=block, arm=arm, left=nl, right=nr, calls=reps, elapsed_ns=ns,
                         **(dict(creates=events[0], starts=events[1], joins=events[2]) if audit else {})))
    return data


def summarize(result):
    rows = result["blocks"]
    print("left right serial_pair_us joined_pair_us joined/serial ci_low ci_high")
    for nl, nr in SHAPES:
        paired = {}
        for r in rows:
            if (r["left"], r["right"]) == (nl, nr):
                paired.setdefault(r["block"], {})[r["arm"]] = r["elapsed_ns"] / r["calls"]
        ordered = list(paired.values())
        s, j = [median(b[arm] for b in ordered) / 1000 for arm in ARMS]
        ratios = [b["joined"] / b["serial"] for b in ordered if b["serial"]]
        if len(ratios) == len(ordered):
            ci = median_interval(ratios)
            bounds = " ".join(f"{v:.3f}" for v in ci) if ci else "— —"
            relative = f"{median(ratios):7.3f} {bounds}"
        else:
            relative = "      — — —"
        print(f"{nl:6} {nr:6} {s:8.3f} {j:8.3f} {relative}")
    print("left (right empty) serial_pair_us")
    for n in SIZES:
        times = [r["elapsed_ns"] / r["calls"] for r in result["one_worker"] if r["left"] == n and r["block"]]
        print(f"{n:6} {median(times) / 1000:8.3f}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--native", type=Path, default=ROOT / "core/.lake/build/bin/nativeC")
    p.add_argument("--cc", default="clang")
    p.add_argument("--build-dir", type=Path, help="keep the issued C and the plain and instrumented native clients")
    p.add_argument("--blocks", type=int, default=15)
    p.add_argument("--seed", type=int, default=20261115)
    p.add_argument("--output", type=Path)
    p.add_argument("--read", type=Path)
    args = p.parse_args()
    if args.read:
        summarize(json.loads(args.read.read_text()))
        return
    if args.build_dir:
        args.build_dir.mkdir(parents=True, exist_ok=True)
    with (nullcontext(args.build_dir) if args.build_dir else tempfile.TemporaryDirectory()) as scratch:
        target = Path(scratch)
        clocks = build(target, args.native, args.cc)
        audit = observe(target / "clock-audit", [(0, a, l, r, 1) for l,r in SHAPES for a in ARMS], True)
        observations = observe(target / "clock", schedule(args.blocks + 1, args.seed))
        singles = observe(target / "clock", single_workers(args.blocks + 1, args.seed))
    result = dict(host=platform.platform(), cc=invoke([args.cc, "--version"], stdout=subprocess.PIPE).stdout.splitlines()[0],
                  cpus=sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None,
                  compile_once=clocks, seed=args.seed, audit=audit, one_worker=singles,
                  warmup=[r for r in observations if r["block"] == 0], blocks=[r for r in observations if r["block"]])
    if args.output:
        args.output.write_text(json.dumps(result, separators=(",", ":")) + "\n")
    summarize(result)


if __name__ == "__main__":
    main()
