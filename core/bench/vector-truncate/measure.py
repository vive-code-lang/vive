"""Compare complete word and owned Vec truncation lifecycles with Rust 1.88."""
import argparse
from collections import defaultdict
import csv
from functools import cache
import json
from itertools import product
import os
from pathlib import Path
from statistics import median, quantiles
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path[:0] = [str(CORE), str(HERE.parent / "btree-into")]
from bench.algorithms.measure import CLOCK, MASK, SIZES, run
from sample_clear import LAYOUTS, measure

KINDS = ("cut_word", "cut_owner")
MODES = range(6)
ARMS = {"vive": 0, "rust": 0}


@cache
def model(n, mode):
    rounds, boundary, refill = (
        (0, 0, n), (1, 0, 0), (1, n // 2, n), (4, 0, n),
        (4, max(0, n - 1), n), (4, MASK, n))[mode]
    vec = []
    h, created = 7, 0
    for epoch in range(rounds + 1):
        target = n if epoch == 0 else refill
        created += target - len(vec)
        vec.extend(((epoch * 65537 + i) * 2654435761 + 97) & MASK for i in range(len(vec), target))
        h = (h * 33 + len(vec)) & MASK
        if vec:
            h = (h * 33 + vec[-1]) & MASK
        if epoch < rounds:
            del vec[boundary:]
            h = (h * 33 + len(vec)) & MASK
    for item in reversed(vec):
        h = (h * 33 + item) & MASK
    return h, created


def build(out):
    cc, rust = os.getenv("CC", "clang"), os.getenv("RUSTC", "rustc")
    cflags = ["-O3", "-std=c11", "-march=x86-64-v3"]
    rflags = ["--edition=2021", "--crate-type=staticlib", "-Copt-level=3",
              "-Ctarget-cpu=x86-64-v3", "-Cpanic=abort"]
    stock, audit = out / "rust.a", out / "audit.o"
    run(rust, *rflags, HERE / "clock.rs", "-o", stock)
    run(cc, *cflags, "-c", CLOCK / "alloc_audit.c", "-o", audit)
    for kind in KINDS:
        unit, native = out / (kind + ".c"), out / (kind + ".o")
        unit.write_text(run(CORE / ".lake/build/bin/nativeC", "export", HERE / "workload.vive",
                            kind, "vive_" + kind).stdout)
        run(cc, *cflags, "-I", CORE / "runtime", "-DVIVE_OBSERVE=0", "-c", unit, "-o", native)
        for lang, symbol, obj in [("vive", "vive_" + kind, native), ("rust", "run_" + kind, stock)]:
            driver = out / f"{kind}-{lang}-driver.o"
            run(cc, *cflags, "-DKERNEL=" + symbol, "-c", CLOCK / "driver.c", "-o", driver)
            for layout, objects in zip(LAYOUTS, ((driver, obj), (obj, driver)), strict=True):
                run(cc, "-Wl,-u," + symbol, *objects, "-pthread", "-lm", "-ldl",
                    "-o", out / f"{kind}-{lang}-{layout}")
            run(cc, *cflags, "-DKERNEL=" + symbol, "-DOWNED_ALLOC_AUDIT=1", CLOCK / "driver.c",
                audit, obj, "-pthread", "-lm", "-ldl", "-o", out / f"{kind}-{lang}-audit")
    return dict(source=run("git", "-C", CORE, "rev-parse", "HEAD").stdout.strip(),
                cc=run(cc, "--version").stdout.splitlines()[0],
                rust=run(rust, "--version", "--verbose").stdout.strip(), cflags=cflags, rustflags=rflags)


def check(out):
    native = refs = allocations = 0
    with (out / "suffix-allocations.tsv").open("w") as f:
        table = csv.writer(f, delimiter="\t", lineterminator="\n")
        table.writerow(("kind", "n", "mode", "arm", "malloc", "calloc", "initial_realloc", "frees",
                        "resizes", "sixteen_byte", "expected_payloads", "digest"))
        for kind, n, mode in product(KINDS, (0, 1, 4, 17, *SIZES), MODES):
            expected, created = model(n, mode)
            if n <= 17:
                result = run(CORE / ".lake/build/bin/nativeC", "reference", HERE / "workload.vive",
                             kind, str(n), str(mode), "--fuel", "2000000")
                assert json.loads(result.stdout) == dict(status="ok", result=expected)
                refs += 1
            for arm in ARMS:
                for layout in LAYOUTS:
                    result = run(out / f"{kind}-{arm}-{layout}", str(n), str(mode), "1")
                    assert int(result.stdout.split()[0]) == expected, (kind, n, mode, arm)
                    native += 1
                if n in SIZES:
                    result = run(out / f"{kind}-{arm}-audit", str(n), str(mode), "1")
                    counts = list(map(int, result.stderr.split()))
                    payloads = created if kind == "cut_owner" else 0
                    assert int(result.stdout.split()[0]) == expected
                    assert sum(counts[:3]) == counts[3] == payloads + 1 and counts[4:] == [0, payloads], (
                        kind, n, mode, arm, counts, payloads)
                    table.writerow((kind, n, mode, arm, *counts, payloads, expected))
                    allocations += 1
    print(f"{native} native/stock lifecycles, {refs} Reference, {allocations} allocation histories", flush=True)


def write_ratios(out):
    samples = {r["pid"]: r for r in map(json.loads, (out / "suffix-samples.jsonl").read_text().splitlines())}
    cells = defaultdict(list)
    for group in map(json.loads, (out / "suffix-groups.jsonl").read_text().splitlines()):
        if group["accepted"]:
            pair = [samples[pid] for pid in group["pids"]]
            times = {r["arm"]: r["elapsed_ns"] / r["repeats"] for r in pair}
            cells[tuple(group["case"])].append((times["vive"], times["rust"]))
    with (out / "suffix-ratios.tsv").open("w") as f:
        table = csv.writer(f, delimiter="\t", lineterminator="\n")
        table.writerow(("kind", "n", "mode", "layout", "pairs", "vive_ns", "rust_ns", "q25", "median", "q75"))
        for key, values in sorted(cells.items()):
            ratios = [a / b for a, b in values]
            quartiles = quantiles(ratios, n=4, method="inclusive")
            vive, rust = zip(*values)
            table.writerow((*key, len(values), round(median(vive)), round(median(rust)),
                            *(f"{q:.5f}" for q in quartiles)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--target-ms", type=int, default=175)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    environment = build(out)
    check(out)
    (out / "environment.json").write_text(json.dumps(environment, indent=2) + "\n")
    if args.cpu is not None:
        measure(out, args.cpu, list(product(KINDS, SIZES, MODES, LAYOUTS)),
                lambda kind, n, mode: model(n, mode)[0], args.target_ms,
                modes=ARMS, seed=189039, name="suffix")
        write_ratios(out)


if __name__ == "__main__":
    main()
