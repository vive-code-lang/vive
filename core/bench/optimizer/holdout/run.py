"""Measure the full copied-buffer compaction ABI with matched, runtime-generated inputs."""
import argparse
from itertools import groupby
import os
from pathlib import Path
import random
import re
import sys

from check import check, oracle

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bench import CFLAGS, balanced_orders, host, output, record, run, summarize
from containers import RUSTFLAGS

SHAPES = ("unique", "mixed", "long")
CALLS = {4096: 256, 131072: 8}
SEEDS = (17, 831, 0x9E3779B97F4A7C15, 0xD1B54A32D192ED03)
CASES = {f"{shape}-{n}": (shape, n) for n in CALLS for shape in SHAPES}


def build(name, compiler, runtime, root):
    root.mkdir(exist_ok=True)
    symbol = f"{name}_compact" if compiler is None else "vive_compact"
    cflags = [*CFLAGS, "-fPIC", "-std=c11", "-I", runtime]
    for src, dst in [(HERE / "control.c", "control.o"), (runtime / "runtime.c", "runtime.o"),
                     (HERE / "driver.c", "driver.o")]:
        run("clang", *cflags, f"-DHOLDOUT_FN={symbol}", "-c", src, "-o", root / dst)
    if compiler:
        source = root / "compact.c"
        source.write_text(output(compiler, "export", HERE / "compact.vive", "compact", symbol))
        obj = root / "compact.o"
        run("clang", *cflags, "-c", source, "-o", obj)
    elif name == "cpp":
        obj = root / "compact.o"
        run("clang++", *CFLAGS, "-fPIC", "-std=c++20", "-fno-exceptions", "-fno-rtti",
            "-c", HERE / "compact.cpp", "-o", obj)
    else:
        obj = root / "libcompact.a"
        run("rustc", *RUSTFLAGS, "-Crelocation-model=pic", HERE / "compact.rs", "-o", obj)
    objects = [obj, root / "control.o", root / "runtime.o", "-Wl,--gc-sections", "-pthread", "-lm", "-ldl"]
    exe = root / "run"
    run("clang", root / "driver.o", *objects, "-o", exe)
    library = root / "libcheck.so"
    run("clang", "-shared", f"-Wl,-u,{symbol}", *objects, "-o", library)
    checked = check(library, symbol)
    symbols = output("nm", "-S", "--defined-only", exe)
    size = int(re.search(rf"^[0-9a-f]+ ([0-9a-f]+) [Tt] {symbol}$", symbols, re.M)[1], 16)
    return checked, size


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, required=True)
    parser.add_argument("--baseline-runtime", type=Path, required=True)
    parser.add_argument("--baseline-revision", required=True)
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--candidate-runtime", type=Path, required=True)
    parser.add_argument("--candidate-revision", required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--records", type=Path)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--cycles", type=int, default=6)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    methods = {"baseline": (args.baseline, args.baseline_runtime), "candidate": (args.candidate, args.candidate_runtime),
               "rust": (None, args.candidate_runtime), "cpp": (None, args.candidate_runtime)}
    builds = {s: build(s, c, runtime, out / s) for s, (c, runtime) in methods.items()}
    expected = {}
    for case, (shape, n) in CASES.items():
        for seed in SEEDS:
            words = list(map(int, output(out / "cpp/run", "--dump", shape, str(n), str(seed)).splitlines()))
            expected[case, seed] = (oracle(words), sum(1 for _ in groupby(words[1:])))

    os.sched_setaffinity(0, {args.cpu})

    def sample(name, case, seed, calls):
        shape, n = CASES[case]
        ok, digest, ns, runs = map(int, output(out / name / "run", shape, str(n), str(seed), str(calls)).split())
        assert ok and (digest, runs) == expected[case, seed], (name, case, seed)
        return ns

    for name in methods:
        for case in CASES:
            sample(name, case, SEEDS[0], 2)
    timings = []
    orders = balanced_orders(list(methods))
    rng = random.Random(82481)
    for cycle in range(args.cycles):
        rng.shuffle(orders)
        for i, order in enumerate(orders):
            trial = cycle * len(orders) + i
            seed = SEEDS[(i + cycle) % len(SEEDS)]
            for case in rng.sample(list(CASES), len(CASES)):
                calls = CALLS[CASES[case][1]]
                for position, name in enumerate(order):
                    ns = sample(name, case, seed, calls)
                    timings.append(dict(case=case, trial=trial, position=position, method=name, seed=seed,
                                        calls=calls, runs=expected[case, seed][1], elapsed_ns=ns))
    report = host(args.cpu)
    report.update(scope=__doc__, baseline_revision=args.baseline_revision, candidate_revision=args.candidate_revision,
                  cflags=[*CFLAGS, "-fPIC", "-std=c11"], cppflags=[*CFLAGS, "-fPIC", "-std=c++20", "-fno-exceptions", "-fno-rtti"],
                  rustflags=[*RUSTFLAGS, "-Crelocation-model=pic"], link_flags=["-Wl,--gc-sections", "-pthread", "-lm", "-ldl"],
                  edge_calls={s: x[0] for s,x in builds.items()}, abi_symbol_bytes={s: x[1] for s,x in builds.items()},
                  size_scope="Entry symbol only, excluding separately compiled helpers and the runtime.",
                  cases=CASES, calls_per_input_size=CALLS, seeds=SEEDS, cycles=args.cycles,
                  summary=summarize(CASES, methods, timings, "candidate"), timings=timings)
    record(out, args.records, "compact-linux", report)


if __name__ == "__main__":
    main()
