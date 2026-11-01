"""Compare complete native calls from two Vive compilers with Rust and C++ on Linux x86-64.

The ordinary walk keeps both results observable without enabling VIVE_OBSERVE.
The prefix workload uses the public copied-buffer export. Timing includes the
same allocation, copy where applicable, bounds failures, release and disposal.
Initialization of external inputs, oracles, reporting and process start are untimed.
"""
import argparse
import csv
import functools
import itertools
import json
import os
import platform
from pathlib import Path
import random
import re
import statistics
import subprocess


HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
WORK = HERE / "workloads"
WALK = CORE / "bench/ordinary"
MASK = 2**64 - 1
CFLAGS = ["-O3", "-march=x86-64-v3", "-ffunction-sections"]
RUSTFLAGS = ["--edition=2021", "--crate-type=lib", "--emit=obj", "-Copt-level=3",
             "-Cpanic=abort", "-Ctarget-cpu=x86-64-v3", "-Ccodegen-units=1"]
# Argument triples are physical words, logical prefix length (or walk mode), and calls per sample.
CASES = {"walk-short": (0, 1, 256), "walk-long": (0, 0, 2),
         "prefix-32": (33, 32, 16_384), "prefix-4096": (4097, 4096, 256),
         "prefix-131072": (131_073, 131_072, 12)}


def output(*args):
    return subprocess.check_output(args, text=True)


def frame_source(backend, source, procedure):
    tool = Path(backend).resolve().with_name("optimizerFrame")
    if not tool.is_file():
        subprocess.run(["lake", "build", "optimizerFrame"], cwd=tool.parents[3], check=True)
    return output(tool, source, procedure)


def run(*args):
    subprocess.run(args, check=True)


def build(name, compiler, runtime, out):
    root = out / name
    root.mkdir(exist_ok=True)

    def compile_c(src, obj, *flags):
        run("clang", *CFLAGS, "-std=c11", "-I", runtime, "-I", root, *flags, "-c", src, "-o", root / obj)

    if compiler:
        (root / "walk.c").write_text(frame_source(compiler, WALK / "walk.vive", "main"))
        (root / "prefix.c").write_text(output(compiler, "export", WORK / "prefix.vive", "prefix_digest", "vive_prefix"))
        compile_c(WORK / "walk-adapter.c", "walk.o", "-DVIVE_WALK")
        compile_c(root / "prefix.c", "prefix.o")
        objects = {"walk": ["walk.o"], "prefix": ["prefix.o"]}
    else:
        for case, source in [("walk", WALK), ("prefix", WORK)]:
            if name == "rust":
                run("rustc", *RUSTFLAGS, source / f"{case}.rs", "-o", root / f"{case}.o")
            else:
                run("clang++", *CFLAGS, "-std=c++20", "-fno-exceptions", "-fno-rtti",
                    "-c", source / f"{case}.cpp", "-o", root / f"{case}.o")
        compile_c(WORK / "walk-adapter.c", "walk-adapter.o")
        compile_c(WORK / "copy-adapter.c", "copy-adapter.o")
        objects = {"walk": ["walk.o", "walk-adapter.o"], "prefix": ["prefix.o", "copy-adapter.o"]}

    sizes = {}
    for case, symbol in [("walk", "bench_walk"), ("prefix", "vive_prefix")]:
        obj = root / f"{case}-application.o"
        run("ld", "-r", "--gc-sections", "-u", symbol, *[root / fn for fn in objects[case]], "-o", obj)
        text = output("size", "-A", obj)
        sizes[case] = sum(map(int, re.findall(r"^\.text\S*\s+(\d+)", text, re.M)))
        (root / f"{case}.asm").write_text(output("objdump", "-drw", "-Mintel", obj))
    compile_c(runtime / "runtime.c", "runtime.o")
    compile_c(WORK / "driver.c", "driver.o")
    run("clang", "-pthread", "-Wl,--gc-sections", *[root / obj for obj in
        ["walk-application.o", "prefix-application.o", "driver.o", "runtime.o"]], "-o", root / "run")
    return sizes


@functools.cache
def walk_result(short):
    cursor, digest, steps = (17, 0, 8191) if short else (197, 0, 4194303)
    for _ in range(steps):
        cursor = (5 * cursor + 1) % 4096
        digest = (33 * digest + cursor) & MASK
    return 1, cursor, digest


@functools.cache
def expected(kind, length, count, seed, deny):
    if deny or kind == "prefix" and (not length or count >= length):
        return 0, MASK, MASK
    if kind == "walk":
        return walk_result(bool(count))
    state, prefix, result = seed, 0, 0
    prefixes = []
    for _ in range(count):
        state = (state * 6364136223846793005 + 1442695040888963407) & MASK
        prefix = (prefix + state) & MASK
        prefixes.append(prefix)
    for p in reversed(prefixes):
        result = ((result * 33) ^ p) & MASK
    return 1, MASK, result


def sample(out, method, kind, length, count, seed, calls, deny=0):
    a, b, c, ns = map(int, output(out / method / "run", kind, str(length), str(count),
                                  str(seed), str(calls), str(deny)).split())
    assert (a, b, c) == expected(kind, length, count, seed, deny), (method, kind, length, count, seed)
    return ns


def balanced_orders(names):
    # Balance position and immediate predecessor in each complete cycle.
    n = len(names)
    if n == 3:
        return list(itertools.permutations(names))
    offsets = [0] + [(i + 1) // 2 if i % 2 else n - i // 2 for i in range(1, n)]
    rotations = [[names[(i + k) % n] for i in offsets] for k in range(n)]
    return rotations if n % 2 == 0 else rotations + [row[::-1] for row in rotations]


def summarize(cases, names, timings, ref):
    summary = {}
    for case in cases:
        values = {name: [r["elapsed_ns"] / r["calls"] for r in timings if r["case"] == case and r["method"] == name]
                  for name in names}
        ns = {name: statistics.median(v) for name, v in values.items()}
        ratios = {name: [a/b for a, b in zip(values[ref], v)] for name, v in values.items()}
        summary[case] = dict(median_ns=ns, ratio_numerator=ref,
                             paired_time_ratio={n: statistics.median(rr) for n, rr in ratios.items()},
                             paired_ratio_iqr={n: statistics.quantiles(rr, method="inclusive")[::2]
                                               for n, rr in ratios.items()})
        print(case, " | ".join(f"{name} {time:.0f} ns" for name, time in ns.items()))
    return summary


def host(cpu):
    model = next(line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                 if line.startswith("model name"))
    return dict(cpu=cpu, model=model, platform=platform.platform(), cflags=CFLAGS, rustflags=RUSTFLAGS,
                clang=output("clang", "--version").splitlines()[0],
                clangxx=output("clang++", "--version").splitlines()[0], rustc=output("rustc", "--version").strip(),
                observed=False)


def record(out, records, stem, report):
    (out / "results.json").write_text(json.dumps(report, indent=2) + "\n")
    if records:
        records.mkdir(parents=True, exist_ok=True)
        rows = report.pop("timings")
        tsv = records / (stem + ".tsv")
        with tsv.open("w") as f:
            writer = csv.DictWriter(f, fieldnames=rows[0], delimiter="\t", lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
        report["raw_samples"] = tsv.name
        (records / (stem + ".json")).write_text(json.dumps(report, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, required=True, help="baseline nativeC executable")
    parser.add_argument("--baseline-runtime", type=Path, required=True)
    parser.add_argument("--baseline-revision", help="source commit for the frozen baseline")
    parser.add_argument("--candidate", type=Path, help="optional candidate nativeC executable")
    parser.add_argument("--candidate-runtime", type=Path, default=CORE / "runtime")
    parser.add_argument("--candidate-revision", help="source commit or description of an uncommitted build")
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--out", type=Path, required=True, help="builds, disassembly and results directory")
    parser.add_argument("--records", type=Path, help="also save portable metadata and raw TSV")
    parser.add_argument("--stem", default="ordinary-linux", help="record filename stem")
    parser.add_argument("--workload", choices=["walk", "prefix"], help="measure just the selected program")
    parser.add_argument("--cycles", type=int, default=2, help="blocks of balanced method orders")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    versions = {"baseline": (args.baseline, args.baseline_runtime)}
    if args.candidate:
        versions["candidate"] = (args.candidate, args.candidate_runtime)
    versions.update(cpp=(None, args.baseline_runtime), rust=(None, args.baseline_runtime))
    sizes = {name: build(name, compiler, runtime, out) for name, (compiler, runtime) in versions.items()}
    cases = {name: values for name, values in CASES.items()
             if args.workload is None or name.startswith(args.workload + "-")}

    os.sched_setaffinity(0, {args.cpu})
    for name in versions:
        for short in [True, False]:
            sample(out, name, "walk", 0, int(short), 0, 1, deny=1)
        for length, count in [(0, 0), (1, 0), (9, 3), (3, 3), (4, MASK)]:
            sample(out, name, "prefix", length, count, MASK, 1)
        sample(out, name, "prefix", 3, 2, 0, 1, deny=1)
        for case, (length, count, calls) in cases.items():
            sample(out, name, case.split("-")[0], length, count, 17, max(1, calls // 4))

    names = list(versions)
    orders = balanced_orders(names)
    rng = random.Random(82481)
    timings = []
    for cycle in range(args.cycles):
        rng.shuffle(orders)
        for j, order in enumerate(orders):
            trial = cycle * len(orders) + j
            for case in rng.sample(list(cases), len(cases)):
                length, count, calls = cases[case]
                seed = rng.getrandbits(64)
                kind = case.split("-")[0]
                expected(kind, length, count, seed, 0)
                for position, name in enumerate(order):
                    ns = sample(out, name, kind, length, count, seed, calls)
                    timings.append(dict(case=case, trial=trial, position=position, method=name, seed=seed,
                                        calls=calls, elapsed_ns=ns))

    summary = summarize(cases, names, timings, "candidate" if args.candidate else "baseline")
    report = dict(**host(args.cpu),
                  compilers={k: getattr(args, k + "_revision") for k, (c, _) in versions.items() if c},
                  text_bytes=sizes, text_scope="Retained application .text including ABI adapter; excludes driver/runtime.",
                  c_standard="c11", cpp_flags=["-std=c++20", "-fno-exceptions", "-fno-rtti"],
                  link_flags=["-pthread", "-Wl,--gc-sections"], cycles=args.cycles,
                  prefix_controls="C++ and Rust transform min(declared, available) mutable slots, then "
                                  "fail on truncation or traverse that slice backwards. A truncated input "
                                  "has the same privately mutated prefix as the checked Vive error path.",
                  scope=__doc__, cases=cases, summary=summary, timings=timings)
    record(out, args.records, args.stem, report)


if __name__ == "__main__":
    main()
