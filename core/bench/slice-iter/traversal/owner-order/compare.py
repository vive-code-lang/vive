"""Compare two prepared Vive slice builds with stock Rust and a C++20 span."""
import argparse
import csv
from importlib import import_module
from itertools import product
import json
import os
from pathlib import Path
import shutil
from statistics import median, quantiles
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3]
sys.path.insert(0, str(CORE))
iterator = import_module("bench.slice-iter.traversal.measure")
runner = iterator.runner
KINDS = iterator.KINDS
MODES = (1, 2, 3)
ARMS = ("old", "fast", "rust", "cpp")


def prepare(out, old, new, baseline_root):
    cc, cxx = os.getenv("CC", "clang-18"), os.getenv("CXX", "clang++-18")
    environment = json.loads((new / "environment.json").read_text())
    cflags = environment["cflags"]
    cpp_flags = [f if f != "-std=c11" else "-std=c++20" for f in cflags]
    root = CORE.parent
    controls = []
    for kind in KINDS:
        own = int(kind.endswith("_owner"))
        sub = out / kind
        sub.mkdir()
        # Use the original driver, bridge and source-path spelling in both link layouts.
        native = sub / "candidate.o"
        sp.run([cc, *cflags, f"-ffile-prefix-map={root}={baseline_root}", "-I", CORE / "runtime",
                "-I", new / kind, f"-DOWNER={own}", f"-DTRAVERSE={environment['workers'][kind]}",
                "-DVIVE_OBSERVE=0", "-c", CORE / "bench/slice-chunks/traversal/fixture.c", "-o", native], check=True)
        cpp = sub / "cpp.o"
        sp.run([cxx, *cpp_flags, f"-DOWNER={own}", "-c", HERE / "stock.cpp", "-o", cpp], check=True)
        for layout in runner.LAYOUTS:
            for arm, kernel, linker in (("fast", native, cc), ("cpp", cpp, cxx)):
                driver, bridge = old / kind / "driver.o", old / "bridge.o"
                objs = [driver, bridge, kernel] if layout == "clock-first" else [kernel, bridge, driver]
                sp.run([linker, "-Wl,-u,state_query", *objs, "-pthread", "-lm", "-ldl", "-o",
                        out / f"{kind}-{arm}-{layout}"], check=True)
            for arm, lang in (("old", "vive"), ("rust", "rust")):
                shutil.copy2(old / f"{kind}-{lang}-{layout}", out / f"{kind}-{arm}-{layout}")
        audit = sub / "audit"
        sp.run([cxx, old / kind / "audit-driver.o", old / "bridge.o", old / "audit.o", cpp,
                "-pthread", "-lm", "-ldl", "-o", audit], check=True)
        for n, mode in product(runner.SIZES, MODES):
            result = sp.run([audit, str(n), str(mode), "3"], text=True, capture_output=True, check=True)
            counts = list(map(int, result.stderr.split()))
            assert counts == [0] * 6 and int(result.stdout.split()[0]) == 3 * iterator.expected(n, mode) & iterator.MASK
            controls.append(dict(kind=kind, n=n, mode=mode, counts=counts))
    return controls


def check(out):
    count = 0
    for kind, n, mode, arm, layout in product(KINDS, (0, 1, 4, 17, *runner.SIZES), MODES, ARMS, runner.LAYOUTS):
        value = int(sp.check_output([out / f"{kind}-{arm}-{layout}", str(n), str(mode), "3"], text=True).split()[0])
        assert value == 3 * iterator.expected(n, mode) & iterator.MASK
        count += 1
    return count


def ratios(out):
    samples = {r["pid"]: r for r in map(json.loads, (out / "strategies-samples.jsonl").read_text().splitlines())}
    cases = {}
    for g in map(json.loads, (out / "strategies-groups.jsonl").read_text().splitlines()):
        if g["accepted"]:
            case = tuple(g["case"])
            cases.setdefault(case, []).append({samples[p]["arm"]: samples[p]["elapsed_ns"] / samples[p]["repeats"]
                                               for p in g["pids"]})
    with (out / "elapsed.tsv").open("w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow("kind n mode layout arm relative_to blocks arm_ns other_ns q25 median q75".split())
        for case, values in sorted(cases.items()):
            for a, b in (("fast", "old"), ("fast", "rust"), ("fast", "cpp"), ("old", "rust"), ("old", "cpp"), ("rust", "cpp")):
                qt = quantiles([v[a] / v[b] for v in values], n=4, method="inclusive")
                w.writerow((*case, a, b, len(values), round(median(v[a] for v in values)),
                            round(median(v[b] for v in values)), *(f"{x:.5f}" for x in qt)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, required=True)
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--baseline-root", type=Path, required=True, help="Source checkout used to compile the baseline")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cpu", type=int)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True)
    audits = prepare(out, args.baseline.resolve(), args.candidate.resolve(), args.baseline_root.resolve())
    count = check(out)
    (out / "controls.json").write_text(json.dumps(dict(output_checks=count, cpp_allocation_checks=audits), indent=2) + "\n")
    print(count, "four-arm outputs;", len(audits), "C++ query allocation checks")
    if args.cpu is not None:
        cases = list(product(KINDS, runner.SIZES, MODES, runner.LAYOUTS))
        runner.measure(out, args.cpu, cases, lambda _, n, mode: iterator.expected(n, mode), 175,
                       modes=dict.fromkeys(ARMS, 0), seed=809037, name="strategies")
        ratios(out)
