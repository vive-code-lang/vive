"""Build and measure matched vector lifecycles in two link layouts."""
import argparse
from collections import defaultdict
import csv
import json
from itertools import product
import os
from pathlib import Path
import shutil
from statistics import median, quantiles
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path[:0] = [str(CORE), str(HERE.parent / "btree-into")]
from bench.algorithms.measure import CLOCK, SIZES, run
from sample_clear import LAYOUTS, measure

ARMS = {"vive": 0, "rust": 0}


def build(out, here, kinds, cpp=None):
    cc, rust = os.getenv("CC", "clang"), os.getenv("RUSTC", "rustc")
    cflags = ["-O3", "-std=c11", "-march=x86-64-v3"]
    rflags = ["--edition=2021", "--crate-type=staticlib", "-Copt-level=3",
              "-Ctarget-cpu=x86-64-v3", "-Cpanic=abort"]
    stock, audit = out / "rust.a", out / "audit.o"
    run(rust, *rflags, here / "clock.rs", "-o", stock)
    run(cc, *cflags, "-c", CLOCK / "alloc_audit.c", "-o", audit)
    controls = [("rust", cc, stock)]
    extra = {}
    if cpp:
        cxx = os.getenv("CXX", "clang++")
        cxxflags = ["-O3", "-std=c++20", "-march=x86-64-v3"]
        run(cxx, *cxxflags, "-c", cpp, "-o", out / "cpp.o")
        controls.append(("cpp", cxx, out / "cpp.o"))
        extra = dict(cxx=run(cxx, "--version").stdout.splitlines()[0], cxxflags=cxxflags)
    for kind in kinds:
        unit, native = out / (kind + ".c"), out / (kind + ".o")
        unit.write_text(run(CORE / ".lake/build/bin/nativeC", "export", here / "workload.vive",
                            kind, "vive_" + kind).stdout)
        run(cc, *cflags, "-I", CORE / "runtime", "-DVIVE_OBSERVE=0", "-c", unit, "-o", native)
        for lang, linker, obj in [("vive", cc, native), *controls]:
            symbol = ("vive_" if lang == "vive" else "run_") + kind
            driver = out / f"{kind}-{lang}-driver.o"
            run(cc, *cflags, "-DKERNEL=" + symbol, "-c", CLOCK / "driver.c", "-o", driver)
            for layout, objects in zip(LAYOUTS, ((driver, obj), (obj, driver)), strict=True):
                run(linker, "-Wl,-u," + symbol, *objects, "-pthread", "-lm", "-ldl",
                    "-o", out / f"{kind}-{lang}-{layout}")
            audit_driver = out / f"{kind}-{lang}-audit-driver.o"
            run(cc, *cflags, "-DKERNEL=" + symbol, "-DOWNED_ALLOC_AUDIT=1", "-c", CLOCK / "driver.c",
                "-o", audit_driver)
            run(linker, audit_driver, audit, obj, "-pthread", "-lm", "-ldl",
                "-o", out / f"{kind}-{lang}-audit")
    return dict(source=run("git", "-C", CORE, "rev-parse", "HEAD").stdout.strip(),
                cc=run(cc, "--version").stdout.splitlines()[0],
                rust=run(rust, "--version", "--verbose").stdout.strip(), cflags=cflags, rustflags=rflags, **extra)


def check(out, here, kinds, modes, model, name, storage_counts=None, *, arms=ARMS, small_backings=None):
    native = refs = allocations = 0
    with (out / f"{name}-allocations.tsv").open("w") as f:
        table = csv.writer(f, delimiter="\t", lineterminator="\n")
        table.writerow(("kind", "n", "mode", "arm", "malloc", "calloc", "initial_realloc", "frees",
                        "resizes", "sixteen_byte", "expected_payloads", "digest"))
        for kind, n, mode in product(kinds, (0, 1, 4, 17, *SIZES), modes):
            expected, created = model(n, mode)
            if n <= 17:
                result = run(CORE / ".lake/build/bin/nativeC", "reference", here / "workload.vive",
                             kind, str(n), str(mode), "--fuel", "2000000")
                assert json.loads(result.stdout) == dict(status="ok", result=expected)
                refs += 1
            for arm in arms:
                for layout in LAYOUTS:
                    result = run(out / f"{kind}-{arm}-{layout}", str(n), str(mode), "1")
                    assert int(result.stdout.split()[0]) == expected, (kind, n, mode, arm)
                    native += 1
                if n in SIZES:
                    result = run(out / f"{kind}-{arm}-audit", str(n), str(mode), "1")
                    counts = list(map(int, result.stderr.split()))
                    payloads = created if kinds[kind] else 0
                    assert int(result.stdout.split()[0]) == expected
                    backings, resizes = storage_counts(n, mode, arm) if storage_counts else (1, 0)
                    assert sum(counts[:3]) == counts[3] == payloads + backings
                    expected_small = payloads + (small_backings(kind, n, mode) if small_backings else 0)
                    assert counts[4:] == [resizes, expected_small], (kind, n, mode, arm, counts)
                    table.writerow((kind, n, mode, arm, *counts, payloads, expected))
                    allocations += 1
    print(f"{native} native/stock lifecycles, {refs} Reference, {allocations} allocation histories", flush=True)


def write_ratios(out, name, baseline="rust"):
    samples = {r["pid"]: r for r in map(json.loads, (out / f"{name}-samples.jsonl").read_text().splitlines())}
    cells = defaultdict(list)
    for group in map(json.loads, (out / f"{name}-groups.jsonl").read_text().splitlines()):
        if group["accepted"]:
            pair = [samples[pid] for pid in group["pids"]]
            times = {r["arm"]: r["elapsed_ns"] / r["repeats"] for r in pair}
            cells[tuple(group["case"])].append((times["vive"], times[baseline]))
    label = name if baseline == "rust" else f"{name}-{baseline}"
    with (out / f"{label}-ratios.tsv").open("w") as f:
        table = csv.writer(f, delimiter="\t", lineterminator="\n")
        table.writerow(("kind", "n", "mode", "layout", "pairs", "vive_ns", baseline + "_ns", "q25", "median", "q75"))
        for key, values in sorted(cells.items()):
            ratios = [a / b for a, b in values]
            quartiles = quantiles(ratios, n=4, method="inclusive")
            vive, other = zip(*values)
            table.writerow((*key, len(values), round(median(vive)), round(median(other)),
                            *(f"{q:.5f}" for q in quartiles)))


def strategy_ratios(out, baseline, candidate):
    rows = {r["pid"]: r for r in map(json.loads, (out / "strategies-samples.jsonl").read_text().splitlines())}
    cells = defaultdict(list)
    for group in map(json.loads, (out / "strategies-groups.jsonl").read_text().splitlines()):
        if group["accepted"]:
            members = [rows[p] for p in group["pids"]]
            cells[tuple(group["case"])].append({r["arm"]: r["elapsed_ns"] / r["repeats"] for r in members})
    with (out / "strategies-ratios.tsv").open("w") as f:
        table = csv.writer(f, delimiter="\t", lineterminator="\n")
        table.writerow(("kind", "n", "mode", "layout", "arm", "relative_to", "blocks", "arm_ns", "other_ns",
                        "q25", "median", "q75"))
        for key, groups in sorted(cells.items()):
            for a, b in ((candidate, baseline), (baseline, "rust"), (candidate, "rust")):
                quartiles = quantiles([t[a] / t[b] for t in groups], n=4, method="inclusive")
                table.writerow((*key, a, b, len(groups), round(median(t[a] for t in groups)),
                                round(median(t[b] for t in groups)), *(f"{v:.5f}" for v in quartiles)))


def compare_products(out, baseline, candidate, kinds, modes, model, cpu, target_ms, seed, *, per_arm_time=False):
    """Compare two prebuilt Vive variants and one stock Rust arm in all six orders."""
    (base_name, base_dir), (variant_name, variant_dir) = baseline, candidate
    sources = {base_name: (base_dir, "vive"), variant_name: (variant_dir, "vive"),
               "rust": (base_dir, "rust")}
    out.mkdir(parents=True)
    for kind, layout, arm in product(kinds, LAYOUTS, sources):
        directory, language = sources[arm]
        shutil.copy2(directory / f"{kind}-{language}-{layout}", out / f"{kind}-{arm}-{layout}")
    measure(out, cpu, list(product(kinds, SIZES, modes, LAYOUTS)),
            lambda kind, n, mode: model(n, mode)[0], target_ms,
            modes=dict.fromkeys(sources, 0), seed=seed, name="strategies", per_arm_time=per_arm_time)
    strategy_ratios(out, base_name, variant_name)


def compare(here, kinds, modes, model, name, seed, description, *, storage_counts=None, small_backings=None, cpp=None):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--target-ms", type=int, default=175)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    arms = {**ARMS, "cpp": 0} if cpp else ARMS
    environment = build(out, here, kinds, cpp)
    check(out, here, kinds, modes, model, name, storage_counts, arms=arms, small_backings=small_backings)
    (out / "environment.json").write_text(json.dumps(environment, indent=2) + "\n")
    if args.cpu is not None:
        measure(out, args.cpu, list(product(kinds, SIZES, modes, LAYOUTS)),
                lambda kind, n, mode: model(n, mode)[0], args.target_ms,
                modes=arms, seed=seed, name=name)
        write_ratios(out, name)
        if cpp:
            write_ratios(out, name, "cpp")
