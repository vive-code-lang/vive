"""Time whole checked collection lifetimes against the existing std-library controls.

The timer calls the unchanged generated Core procedure with observations off and
consumes its returned digest. It excludes CLI output, process start and oracles.
Vive checks allocation refusal separately. Comparisons to standard collections
cover successful calls (including normal allocation, growth and destruction).
"""
import argparse
import os
from pathlib import Path
import random
import re
import sys

from bench import CFLAGS, CORE, MASK, WORK, balanced_orders, host, output, record, run, summarize

SUITE = CORE / "bench/collections"
sys.path.insert(0, str(SUITE))
from run import CASES, oracle, source

RUSTFLAGS = ["--edition=2021", "--crate-type=staticlib", "-Copt-level=3",
             "-Cpanic=abort", "-Ctarget-cpu=x86-64-v3", "-Ccodegen-units=1"]


def build(name, compiler, runtime, out, cases=CASES):
    root = out / name
    root.mkdir(exist_ok=True)

    def cc(src, obj, *flags):
        run("clang", *CFLAGS, "-std=c11", "-I", runtime, *flags, "-c", src, "-o", obj)

    cc(runtime / "runtime.c", root / "runtime.o")
    cc(WORK / "collection-clock.c", root / "clock.o")
    if name == "rust":
        run("rustc", *RUSTFLAGS, SUITE / "containers.rs", "-o", root / "libcontainers.a")
    if name == "cpp":
        run("clang++", *CFLAGS, "-std=c++20", "-c", SUITE / "containers.cpp", "-o", root / "containers.o")

    sizes, core_sizes = {}, {}
    for case in cases:
        case_dir = root / case
        case_dir.mkdir(exist_ok=True)
        adapter = case_dir / "adapter.o"
        if compiler:
            emitted = output(compiler, source(case_dir, case))
            (case_dir / "collection.c").write_text(emitted)
            # Select the exact entry, frame and returned digest from the CLI's
            # own layout. The adapter uses them with VIVE_OBSERVE=0.
            entry = re.search(r"bool ok = (procedure_\d+)\(rows, words\)", emitted)[1]
            sizestr = re.search(r"uint64_t words\[(\d+)\];", emitted)[1]
            mask = re.search(r"char yes\[\] = \{([^}]+)\}", emitted)[1].split(", ")
            digest, = (i for i, bit in enumerate(mask) if bit == "1")
            cc(WORK / "collection-adapter.c", adapter, "-I", case_dir, "-DVIVE_COLLECTION",
               f"-DENTRY={entry}", f"-DSLOTS={sizestr}", f"-DDIGEST={digest}")
            core_obj = case_dir / "core-application.o"
            run("ld", "-r", "--gc-sections", "-u", "collection", adapter, "-o", core_obj)
            core_sizes[case] = sum(map(int, re.findall(r"^\.text\S*\s+(\d+)",
                                                      output("size", "-A", core_obj), re.M)))
            objects = [core_obj]
        else:
            cc(WORK / "collection-adapter.c", adapter, "-DREF=run_" + case)
            objects = [adapter, root / ("containers.o" if name == "cpp" else "libcontainers.a")]
        linker = "clang++" if name == "cpp" else "clang"
        binary = case_dir / "run"
        run(linker, "-Wl,--gc-sections", root / "clock.o", *objects, root / "runtime.o",
            "-pthread", "-ldl", "-lm", "-o", binary)
        # Linked instructions include the selected standard library/runtime.
        # C++ may use the host's shared libstdc++; sizes describe these ELF files.
        sizes[case] = int(re.search(r"^\.text\s+(\d+)", output("size", "-A", binary), re.M)[1])
    return sizes, core_sizes


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--baseline", type=Path, required=True)
    cli.add_argument("--baseline-runtime", type=Path, required=True)
    cli.add_argument("--baseline-revision")
    cli.add_argument("--candidate", type=Path)
    cli.add_argument("--candidate-runtime", type=Path, default=CORE / "runtime")
    cli.add_argument("--candidate-revision")
    cli.add_argument("--cpu", type=int, required=True)
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--records", type=Path, help="also save portable metadata and raw TSV")
    cli.add_argument("--cycles", type=int, default=3)
    cli.add_argument("--calls", type=int, default=4)
    args = cli.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    versions = {"baseline": (args.baseline, args.baseline_runtime)}
    if args.candidate:
        versions["candidate"] = (args.candidate, args.candidate_runtime)
    versions.update(cpp=(None, args.baseline_runtime), rust=(None, args.baseline_runtime))
    sizes = {name: build(name, compiler, runtime, out) for name, (compiler, runtime) in versions.items()}
    names = list(versions)
    refs = {(case, n): oracle(case, n) for case in CASES for n in (32, 65536)}
    os.sched_setaffinity(0, {args.cpu})

    def sample(name, case, n, calls, deny=0):
        ok, digest, ns = map(int, output(out/name/case/"run", str(n), str(calls), str(deny)).split())
        assert (ok, digest) == ((0, MASK) if deny else (1, refs[case, n])), (name, case, n, deny)
        return ns

    for case in CASES:
        for name in versions:
            sample(name, case, 32, 1)
            sample(name, case, 65536, 2)
            if versions[name][0]:
                sample(name, case, 65536, 1, deny=1)
    orders = balanced_orders(names)
    rng = random.Random(82481)
    timings = []
    for cycle in range(args.cycles):
        rng.shuffle(orders)
        for j, order in enumerate(orders):
            trial = cycle * len(orders) + j
            for case in rng.sample(list(CASES), len(CASES)):
                for position, name in enumerate(order):
                    ns = sample(name, case, 65536, args.calls)
                    timings.append(dict(case=case, trial=trial, position=position, method=name,
                                        calls=args.calls, elapsed_ns=ns))
    summary = summarize(CASES, names, timings, "candidate" if args.candidate else "baseline")
    report = host(args.cpu)
    report.update(rustflags=RUSTFLAGS, linked_text_bytes={k: v[0] for k,v in sizes.items()},
                  vive_application_text_bytes={k: v[1] for k,v in sizes.items() if v[1]},
                  size_scope="Vive application instructions include the adapter, excluding driver/runtime. "
                             "ELF .text excludes shared libraries and includes linked-in standard library code.",
                  c_standard="c11", cpp_flags=["-std=c++20"], link_flags=["-Wl,--gc-sections", "-pthread", "-ldl", "-lm"],
                  scope=__doc__, n=65536, cycles=args.cycles,
                  controls="bench/collections/containers.{cpp,rs}", baseline_revision=args.baseline_revision,
                  candidate_revision=args.candidate_revision, summary=summary, timings=timings)
    record(out, args.records, "collections-linux", report)


if __name__ == "__main__":
    main()
