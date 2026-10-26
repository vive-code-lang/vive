"""Check and time complete search/owned-heap workloads using the collection clock."""
import argparse
from bisect import bisect_left
import csv
from datetime import datetime, timezone
from functools import cache
import itertools
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
CLOCK = HERE.parent / "owned-vector"
KINDS = ("search", "heap", "stable")
CASES = tuple(itertools.product(KINDS, (0, 1)))
SIZES = (4096, 65536)
MASK = 2**64 - 1
SEED = 20261026


def run(*args):
    return subprocess.run(args, text=True, capture_output=True, check=True)


@cache
def digest(kind, n, mode):
    d = 0
    if kind == "search":
        data = [i & ~1 for i in range(n)]
        for i in range(n):
            key = (i * 2654435761 + 109) & (n - 1) if mode else i
            pos = bisect_left(data, key)
            d = ((d * 33 + pos) * 33 + (pos < n and data[pos] == key)) & MASK
    elif kind == "heap":
        def ticket(i):
            return ((i * 2654435761 & MASK) >> 8 & 63, i, i ^ 90)
        first = sorted(map(ticket, range(n)), reverse=True)
        half = n // 2
        rest = sorted(first[half:] + list(map(ticket, range(n, n + half))), reverse=True)
        for record in itertools.chain(first[:half], rest):
            for word in record:
                d = (d * 33 + word) & MASK
    else:
        def rank(i):
            return ((i * 2654435761 & MASK) >> 8 & 63, i >> 3, (n-i-1) >> 3, 0)[mode]
        d = 1
        for i in reversed(sorted(range(n), key=rank)):
            for word in (rank(i), i, i ^ 90):
                d = (d * 33 + word) & MASK
    return d


def build(out, bins, here=HERE, kinds=KINDS, *, controls="controls"):
    cc, cxx, rust = (os.environ.get(key, default) for key, default in
                     (("CC", "clang"), ("CXX", "clang++"), ("RUSTC", "rustc")))
    cflags = ["-O3", "-march=x86-64-v3"]
    rustflags = ["--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Cpanic=abort",
                 "-Ctarget-cpu=x86-64-v3"]
    run(cxx, *cflags, "-std=c++20", "-c", here/f"{controls}.cpp", "-o", out/"cpp.o")
    run(rust, *rustflags, here/f"{controls}.rs", "-o", out/"rust.a")
    run(cc, *cflags, "-std=c11", "-c", CLOCK/"alloc_audit.c", "-o", out/"audit.o")
    for kind in kinds:
        source = here/f"{kind}.vive"
        unit = out/f"{kind}.c"
        unit.write_text(run(bins/"nativeC", "export", source, f"{kind}_run", f"vive_{kind}").stdout)
        run(cc, *cflags, "-std=c11", "-I", CORE/"runtime", "-DVIVE_OBSERVE=0", "-c", unit, "-o", out/f"{kind}.o")
        for app, linker, obj in [("vive", cc, f"{kind}.o"), ("rust", cc, "rust.a"), ("cpp", cxx, "cpp.o")]:
            kernel = ("vive_" if app == "vive" else "run_") + kind
            for audit in (False, True):
                name = f"{kind}-{app}" + ("-audit" if audit else "")
                clock = out/f"{name}-clock.o"
                run(cc, *cflags, "-std=c11", "-DKERNEL=" + kernel, *(["-DOWNED_ALLOC_AUDIT=1"] if audit else []),
                    "-c", CLOCK/"driver.c", "-o", clock)
                run(linker, clock, *([out/"audit.o"] if audit else []), out/obj, "-pthread", "-lm", "-ldl", "-o", out/name)
    return dict(cc=run(cc, "--version").stdout.splitlines()[0], cxx=run(cxx, "--version").stdout.splitlines()[0],
                rust=run(rust, "--version", "--verbose").stdout.strip(), c_flags=cflags, rust_flags=rustflags,
                libc=platform.libc_ver(), platform=platform.platform(), seed=SEED)


def invoke(out, kind, n, mode, app, repeats=1, audit=False, oracle=digest):
    p = run(out/(f"{kind}-{app}" + ("-audit" if audit else "")), str(n), str(mode), str(repeats))
    observed, ns = map(int, p.stdout.split())
    assert observed == (repeats * oracle(kind, n, mode) & MASK), (kind, n, mode, app, observed)
    return ns, p.stderr


def verify(out, bins):
    with (out/"allocations.tsv").open("w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(("case", "n", "mode", "app", "allocations", "frees", "size16", "digest"))
        for kind, mode in CASES:
            for n in (0, 1, 2, 3, 5, 17, 33, *SIZES):
                if n <= 33:
                    p = run(bins/"nativeC", "reference", HERE/f"{kind}.vive", f"{kind}_run", str(n), str(mode),
                            "--fuel", "1000000")
                    assert json.loads(p.stdout) == dict(status="ok", result=digest(kind, n, mode)), p.stdout
                for app in ("vive", "rust", "cpp"):
                    invoke(out, kind, n, mode, app)
                    if n not in SIZES:
                        continue
                    _, counts = invoke(out, kind, n, mode, app, audit=True)
                    m, c, i, frees, _, size16 = map(int, counts.split())
                    assert m + c + i == frees, (kind, n, app, counts)
                    if kind in ("heap", "stable"):
                        assert size16 == (n + n // 2 if kind == "heap" else n), (kind, n, app, counts)
                    w.writerow((kind, n, mode, app, m + c + i, frees, size16, digest(kind, n, mode)))


def measure(out, cpu, modes=CASES, oracle=digest, repeats=8, apps=("vive", "rust", "cpp"), target_ms=None):
    os.sched_setaffinity(0, {cpu})
    rng = random.Random(SEED)
    cases = [(kind, n, mode) for kind, mode in modes for n in SIZES]
    orders, samples, counts = {}, {}, {}
    for case in cases:
        fastest = min(invoke(out, *case, app, repeats, oracle=oracle)[0] for app in apps)
        counts[case] = repeats
        if target_ms is not None:
            # Calibrate all arms with common counts. A longer second pilot
            # captures throughput after startup on short word-valued workloads.
            probe = max(repeats, (30_000_000 * repeats + fastest - 1) // fastest)
            steady = min(invoke(out, *case, app, probe, oracle=oracle)[0] for app in apps)
            target = target_ms * 1_000_000
            counts[case] = max(1, (target * repeats + fastest - 1) // fastest,
                               (target * probe + steady - 1) // steady)
        orders[case] = []
        samples[case] = {app: [] for app in apps}
        cycle = list(itertools.permutations(apps))
        for _ in range(24 // len(cycle)):
            rng.shuffle(cycle)
            orders[case].extend(cycle)
    with (out/"timings.tsv").open("w", buffering=1) as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(("block", "case", "n", "mode", "position", "app", "cpu", "repeats", "elapsed_ns", "digest"))
        for b in range(24):
            rng.shuffle(cases)
            for case in cases:
                for pos, app in enumerate(orders[case][b]):
                    ns, _ = invoke(out, *case, app, counts[case], oracle=oracle)
                    samples[case][app].append(ns)
                    w.writerow((b, *case, pos, app, cpu, counts[case], ns, oracle(*case)))
    for case, sample in sorted(samples.items()):
        for app in apps:
            if app == "vive":
                continue
            ratios = [v / c for v, c in zip(sample["vive"], sample[app])]
            lo, med, hi = statistics.quantiles(ratios, method="inclusive")
            print(*case, "vive/" + app, f"{med:.3f} [{lo:.3f}, {hi:.3f}]")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--bin-dir", type=Path, default=CORE/".lake/build/bin")
    p.add_argument("--cpu", type=int, help="omit to run the checks without timing")
    p.add_argument("--source-revision", help="commit of a source archive outside a Git checkout")
    opt = p.parse_args()
    out = opt.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    bins = opt.bin_dir.resolve()
    revision = opt.source_revision or run("git", "-C", CORE, "rev-parse", "HEAD").stdout.strip()
    started = datetime.now(timezone.utc).isoformat()
    env = build(out, bins)
    env.update(source_revision=revision, run_start_utc=started)
    verify(out, bins)
    print("Reference, all three native implementations and separate allocation audits agree.", flush=True)
    if opt.cpu is not None:
        env.update(cpu=opt.cpu, cpu_model=next(line.split(":",1)[1].strip() for line in
                   Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")),
                   blocks=24, repeats=8)
        measure(out, opt.cpu)
    env["run_end_utc"] = datetime.now(timezone.utc).isoformat()
    (out/"environment.json").write_text(json.dumps(env, indent=2) + "\n")
