"""Time a checked two-output transform through its complete export and its already-owned worker."""
import argparse
import csv
from datetime import datetime, timezone
from functools import cache
import json
import os
import platform
from pathlib import Path
import random
import re
from statistics import median, quantiles
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from bench import balanced_orders

MASK = 2**64 - 1
REPEATS = {"owned": {32: 4096, 4096: 256, 131072: 16}, "complete": {32: 1024, 4096: 32, 131072: 4}}


@cache
def expected(n, stop):
    acc = int(stop <= n)
    for i in range(n):
        x = (i * 1315423911) & MASK if i < stop else 0
        acc = ((acc * 33 + (x >> 8)) * 33 + (x & 255)) & MASK
    return acc


def run(*args):
    return subprocess.check_output(args, text=True)


def build(out, args, vive, methods):
    cc, cxx, rust = (os.environ.get(key, default) for key, default in
                     (("CC", "clang"), ("CXX", "clang++"), ("RUSTC", "rustc")))
    flags = ["-O3", "-march=x86-64-v3"]
    rflags = ["--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Ctarget-cpu=x86-64-v3", "-Cpanic=abort"]
    clock = CORE / "bench/owned-vector"
    run(cc, *flags, "-std=c11", "-c", HERE / "warm.c", "-o", out / "owned-clock.o")
    run(cc, *flags, "-std=c11", "-c", clock / "alloc_audit.c", "-o", out / "audit.o")
    for name in vive:
        native = run(getattr(args, name), "export", HERE / "split.vive", "run", "vive_split")
        signature = r"^static inline bool (vv_(?:rt_)?p_\d+)\(vv_owner \*restrict a0, vv_owner \*restrict a1, vv_owner \*restrict a2, uint64_t \*restrict a3\) \{"
        worker, = re.findall(signature, native, re.MULTILINE)
        unit = out / (name + ".c")
        unit.write_text(native + f"""
bool split(const uint64_t *s, size_t ns, uint64_t *t, size_t nt, uint64_t *v, size_t nv, uint64_t stop) {{
    vv_owner src = {{ (uint64_t *)s, ns }}, tags = {{ t, nt }}, values = {{ v, nv }};
    return {worker}(&src, &tags, &values, &stop);
}}
""")
        run(cc, *flags, "-std=c11", "-I", CORE / "runtime", "-c", unit, "-o", out / (name + ".o"))
    run(cxx, *flags, "-std=c++20", "-c", HERE / "split.cpp", "-o", out / "cpp.o")
    run(rust, *rflags, HERE / "split.rs", "-o", out / "rust.a")
    for name in methods:
        obj = out / ("rust.a" if name == "rust" else name + ".o")
        link = cxx if name == "cpp" else cc
        libs = ["-pthread", "-lm", "-ldl"]
        run(link, out / "owned-clock.o", obj, *libs, "-o", out / ("owned-" + name))
        kernel = "vive_split" if name in vive else "run_split"
        for audit in (False, True):
            run(cc, *flags, "-std=c11", "-DKERNEL=" + kernel, *(["-DOWNED_ALLOC_AUDIT=1"] if audit else []),
                "-c", clock / "driver.c", "-o", out / "complete-clock.o")
            run(link, out / "complete-clock.o", *([out / "audit.o"] if audit else []), obj, *libs,
                "-o", out / ("complete-" + name + ("-audit" if audit else "")))
    return dict(cc=run(cc, "--version").splitlines()[0], cxx=run(cxx, "--version").splitlines()[0],
                rust=run(rust, "--version", "--verbose").strip(), c_flags=flags, rust_flags=rflags)


def sample(out, boundary, name, n, mode, calls, audit=False):
    stop = n // 2 if mode == 1 else n + int(boundary == "complete" and mode == 4)
    if boundary == "owned":
        ns = run(out / ("owned-" + name), str(n), str(mode), str(stop), str(calls))
        return int(ns), ""
    result = subprocess.run([out / ("complete-" + name + ("-audit" if audit else "")), str(n), str(stop), str(calls)],
                            text=True, capture_output=True, check=True)
    got, ns = map(int, result.stdout.split())
    assert got == (calls * expected(n, stop)) & MASK, (name, n, mode, got)
    return ns, result.stderr


def main(args):
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    vive = ("parent", "previous", "candidate") if args.previous else ("parent", "candidate")
    methods = (*vive, "rust", "cpp")
    started = datetime.now(timezone.utc).isoformat()
    env = build(out, args, vive, methods)
    cases = [(b, n, m) for b in REPEATS for n in REPEATS[b] for m in (0, 1, 4)]
    with (out / "allocations.tsv").open("w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(("n", "mode", "method", "allocations", "frees"))
        for name in methods:
            for n in (0, 1, 3, 7, 17, *REPEATS["owned"]):
                for mode in range(5):
                    sample(out, "owned", name, n, mode, 1)
                for mode in (0, 1, 4):
                    _, counts = sample(out, "complete", name, n, mode, 1, audit=True)
                    a,b,c,freed,_,_ = map(int, counts.split())
                    assert a + b + c == freed
                    w.writerow((n, mode, name, a+b+c, freed))
    os.sched_setaffinity(0, {args.cpu})
    rng, times = random.Random(682451), {}
    for b,n,m in cases:
        for method in methods:
            sample(out, b, method, n, m, REPEATS[b][n])
    with (out / "timings.tsv").open("w", buffering=1) as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(("trial","boundary","n","mode","position","method","cpu","calls","elapsed_ns"))
        cycles = 3 if args.previous else 6
        schedule = balanced_orders(methods)
        blocks = cycles * len(schedule)
        for cycle in range(cycles):
            orders = schedule.copy()
            rng.shuffle(orders)
            for step, order in enumerate(orders):
                trial = len(orders) * cycle + step
                for b,n,m in rng.sample(cases, len(cases)):
                    calls = REPEATS[b][n]
                    for pos,name in enumerate(order):
                        ns, _ = sample(out, b, name, n, m, calls)
                        times[trial,b,n,m,name] = ns / calls
                        w.writerow((trial,b,n,m,pos,name,args.cpu,calls,ns))
    for b,n,m in cases:
        print(b,n,m)
        for name in methods:
            ratios = [times[t,b,n,m,"candidate"] / times[t,b,n,m,name] for t in range(blocks)]
            print(name, round(median(times[t,b,n,m,name] for t in range(blocks)),2),
                  [round(v,4) for v in quantiles(ratios,method="inclusive")], sum(v < 1 for v in ratios))
    env.update(parent=args.parent_revision, candidate=args.candidate_revision, cpu=args.cpu, blocks=blocks,
               previous=args.previous_revision, seed=682451, libc=platform.libc_ver(), platform=platform.platform(),
               started=started, finished=datetime.now(timezone.utc).isoformat(),
               cpu_model=next(v.split(":",1)[1].strip() for v in Path("/proc/cpuinfo").read_text().splitlines()
                              if v.startswith("model name")),
               symbols={name:run("nm","-S","--size-sort",out/(name+".o")) for name in vive})
    (out/"environment.json").write_text(json.dumps(env,indent=2)+"\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("parent","candidate"):
        p.add_argument("--" + name, required=True, type=Path)
        p.add_argument("--" + name + "-revision", required=True)
    p.add_argument("--previous", type=Path, help="intermediate compiler for direct paired comparison")
    p.add_argument("--previous-revision")
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--cpu", required=True, type=int)
    args = p.parse_args()
    if bool(args.previous) != bool(args.previous_revision):
        p.error("--previous and --previous-revision must be supplied together")
    main(args)
