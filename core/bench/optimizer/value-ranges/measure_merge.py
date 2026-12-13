"""Time the real stable-sort merge worker, including three independently short inputs."""
import argparse
import csv
from datetime import datetime, timezone
import json
import os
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

METHODS = ("pre", "parent", "candidate")
MODES = ("valid", "short-source", "early-refusal", "short-destination", "short-records")
SEED = 472911


def run(*args):
    return subprocess.check_output(args, text=True)


def build(out, args, cc, flags):
    run(cc, *flags, "-c", HERE / "merge.c", "-o", out / "host.o")
    for name in METHODS:
        source = run(getattr(args, name), "export", CORE / "bench/algorithms/stable.vive", "stable_run", "vive_stable")
        signature = (r"^static inline bool (vv_(?:rt_)?p_\d+)\(vv_buffer \*restrict a0, vv_owner \*restrict a1, "
                     r"vv_owner \*restrict a2, uint64_t \*restrict a3, uint64_t \*restrict a4, uint64_t \*restrict a5\) \{")
        worker, = re.findall(signature, source, re.MULTILINE)
        unit = out / (name + ".c")
        unit.write_text(source + f"""
bool merge(void *records, size_t nv, uint64_t *src, size_t ns, uint64_t *dst, size_t nd,
           uint64_t first, uint64_t middle, uint64_t stop) {{
    vv_buffer vec = {{ .data = records, .len = nv, .cap = nv }};
    vv_owner input = {{ src, ns }}, output = {{ dst, nd }};
    return {worker}(&vec, &input, &output, &first, &middle, &stop);
}}
""")
        run(cc, *flags, "-I", CORE / "runtime", "-c", unit, "-o", out / (name + ".o"))
        run(cc, out / "host.o", out / (name + ".o"), "-o", out / name)


def main(args):
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    cc = os.environ.get("CC", "clang")
    flags = ["-std=c11", "-O3", "-march=x86-64-v3"]
    started = datetime.now(timezone.utc).isoformat()
    build(out, args, cc, flags)
    os.sched_setaffinity(0, {args.cpu})
    rng = random.Random(SEED)
    cases = [(n, mode) for n in (32, 4096) for mode in range(len(MODES))]
    times = {}
    for n, mode in cases:
        for name in METHODS:
            run(out / name, str(n), str(mode), "1")
    with (out / "timings.tsv").open("w", buffering=1) as f:
        wr = csv.writer(f, delimiter="\t", lineterminator="\n")
        wr.writerow(("trial", "n", "mode", "position", "method", "cpu", "calls", "elapsed_ns"))
        for cycle in range(4):
            orders = balanced_orders(METHODS)
            rng.shuffle(orders)
            for step, order in enumerate(orders):
                trial = cycle * len(orders) + step
                for n, mode in rng.sample(cases, len(cases)):
                    calls = 1024 if n == 32 else 32
                    for pos, name in enumerate(order):
                        ns = int(run(out / name, str(n), str(mode), str(calls)))
                        wr.writerow((trial, n, MODES[mode], pos, name, args.cpu, calls, ns))
                        times[trial,n,mode,name] = ns / calls
    for n, mode in cases:
        print(n, MODES[mode])
        for name in METHODS:
            ratios = [times[t,n,mode,"candidate"] / times[t,n,mode,name] for t in range(24)]
            print(name, round(median(times[t,n,mode,name] for t in range(24)), 2),
                  [round(v,4) for v in quantiles(ratios,method="inclusive")], sum(v < 1 for v in ratios))
    env = dict(cc=run(cc,"--version").splitlines()[0], flags=flags, cpu=args.cpu, seed=SEED, blocks=24,
               revisions={n:getattr(args,n+"_revision") for n in METHODS}, started=started,
               finished=datetime.now(timezone.utc).isoformat(),
               cpu_model=next(v.split(":",1)[1].strip() for v in Path("/proc/cpuinfo").read_text().splitlines()
                              if v.startswith("model name")))
    (out / "environment.json").write_text(json.dumps(env, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for method in METHODS:
        parser.add_argument("--"+method, required=True, type=Path)
        parser.add_argument("--"+method+"-revision", required=True)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--cpu", required=True, type=int)
    main(parser.parse_args())
