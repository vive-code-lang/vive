"""Build, verify and time a vector of heap-owning records on one Linux CPU."""

import argparse
import csv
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
MASK = (1 << 64) - 1
SIZES = (4096, 65536)
SEED = 20261025


def run(*cmd, **kwargs):
    return subprocess.run(cmd, check=True, text=True, **kwargs)


def output(*cmd):
    return run(*cmd, capture_output=True).stdout


def oracle(n):
    # Only popped records contribute; compute them from their insertion index
    # directly, independent of any vector implementation or ownership code.
    result = 0
    for i in range(n - 1, n - n // 2 - 1, -1):
        for word in (i, i ^ 90, i + 17):
            result = (33 * result + word) & MASK
    return result


def build(out, controls_only, generated):
    cc, cxx, rustc = (os.environ.get(k, default) for k, default in
                      (("CC", "clang"), ("CXX", "clang++"), ("RUSTC", "rustc")))
    linux = platform.system() == "Linux"
    x86 = platform.machine() == "x86_64"
    flags = ["-O3", *(["-march=x86-64-v3"] if x86 else [])]
    rust_flags = ["--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Cpanic=abort",
                  *(["-Ctarget-cpu=x86-64-v3"] if x86 else [])]
    audit = linux and platform.libc_ver()[0] == "glibc"
    if audit:
        run(cc, *flags, "-std=c11", "-c", HERE/"alloc_audit.c", "-o", out/"audit.o")
    run(cxx, *flags, "-std=c++20", "-c", HERE/"records.cpp", "-o", out/"cpp.o")
    run(rustc, *rust_flags, HERE/"records.rs", "-o", out/"librust.a")
    objects = {"cpp": (cxx, [out/"cpp.o"]), "rust": (cc, [out/"librust.a"])}
    if not controls_only:
        if not generated:
            run("lake", "build", "nativeC", cwd=CORE)
            emitter = CORE/".lake/build/bin/nativeC"
            generated = out/"owned-vector.c"
            generated.write_text(output(emitter, "export", HERE/"workload.vive",
                                        "owned_run", "vive_owned_vector"))
        run(cc, *flags, "-std=c11", "-DVIVE_OBSERVE=0", "-I", CORE/"runtime",
            "-c", generated, "-o", out/"vive.o")
        objects["vive"] = (cc, [out/"vive.o"])
    libs = ["-pthread", "-lm", *(["-ldl"] if linux else [])]
    for app, (linker, parts) in objects.items():
        symbol = "-DKERNEL=" + ("vive_owned_vector" if app == "vive" else "run_owned_vector")
        run(cc, *flags, "-std=c11", symbol, "-c", HERE/"driver.c", "-o", out/"driver.o")
        run(linker, out/"driver.o", *parts, *libs, "-o", out/app)
        if audit:
            run(cc, *flags, "-std=c11", symbol, "-DOWNED_ALLOC_AUDIT=1", "-c", HERE/"driver.c",
                "-o", out/"audit-driver.o")
            run(linker, out/"audit-driver.o", out/"audit.o", *parts, *libs, "-o", out/f"audit-{app}")
    defines = run(cxx, "-std=c++20", "-dM", "-E", "-x", "c++", "-",
                  input="#include <version>\n", capture_output=True).stdout
    (out/"environment.json").write_text(json.dumps({
        "system": platform.platform(), "libc": platform.libc_ver(),
        "cpu": (next((row.split(":", 1)[1].strip() for row in Path("/proc/cpuinfo").read_text().splitlines()
                      if row.startswith("model name")), None) if linux else platform.machine()),
        "cc": output(cc, "--version").splitlines()[0], "cxx": output(cxx, "--version").splitlines()[0],
        "cxx_library": [line for line in defines.splitlines() if line.split()[1] in
                        ("_GLIBCXX_RELEASE", "__GLIBCXX__", "_LIBCPP_VERSION")],
        "rustc": output(rustc, "--version", "--verbose").strip(), "c_flags": flags, "rust_flags": rust_flags,
        "vive_observe": 0, "clock": "CLOCK_MONOTONIC", "seed": SEED,
    }, indent=2) + "\n")
    return tuple(objects), audit


def invoke(exe, n, reserved, repeats, expected):
    sample = run(exe, str(n), str(int(reserved)), str(repeats), capture_output=True)
    actual, elapsed = map(int, sample.stdout.split())
    if actual != (expected * repeats & MASK):
        raise ValueError(f"{exe.name} n={n}, reserved={reserved}: expected {expected} per invocation, got sum {actual}")
    return elapsed, sample.stderr


def verify(out, apps, audit, reference=None):
    sizes = (0, 1, 2, 4, 5, 9, 33, *SIZES)
    observations = []
    for n in sizes:
        expected = oracle(n)
        for reserved in (False, True):
            if reference and n <= 33:
                observed = json.loads(output(reference, "reference", HERE/"workload.vive", "owned_run",
                                             str(n), str(int(reserved))))
                if observed != {"status": "ok", "result": expected}:
                    raise ValueError(f"Vive reference n={n}, reserved={reserved}: {observed}")
            for app in apps:
                invoke(out/app, n, reserved, 1, expected)
                if audit and n in (33, SIZES[-1]):
                    _, counters = invoke(out/f"audit-{app}", n, reserved, 1, expected)
                    mallocs, callocs, initial_reallocs, released, resized, payloads = map(int, counters.split())
                    allocated = mallocs + callocs + initial_reallocs
                    if allocated != released or payloads < n:
                        raise ValueError(f"{app}: unmatched releases or elided payloads: {counters}")
                    observations.append((n, int(reserved), app, allocated, released, resized, payloads,
                                         mallocs, callocs, initial_reallocs))
    if audit:
        with (out/"allocations.tsv").open("w") as f:
            w = csv.writer(f, delimiter="\t", lineterminator="\n")
            w.writerow(("records", "reserved", "app", "allocations", "releases", "reallocations",
                        "16_byte_allocations", "malloc", "calloc", "realloc_null"))
            w.writerows(observations)
    print(f"Independent digest agrees on {len(sizes)} sizes in both capacity modes: {', '.join(apps)}."
          + (" Small inputs also match the Vive interpreter." if reference else ""), flush=True)


def measure(out, apps, cpu, blocks, repeats):
    if platform.system() != "Linux" or blocks < 6 or blocks % 6:
        raise ValueError("Use Linux and a positive multiple of six blocks for balanced execution order.")
    os.sched_setaffinity(0, {cpu})
    rng = random.Random(SEED)
    cases = list(itertools.product(SIZES, (False, True)))
    orders = {case: [] for case in cases}
    digests = {n: oracle(n) for n in SIZES}
    timings = {case: {app: [] for app in apps} for case in cases}
    for n, reserved in cases:
        for app in apps:
            invoke(out/app, n, reserved, repeats, digests[n])
        for _ in range(blocks // 6):
            cycle = list(itertools.permutations(apps))
            rng.shuffle(cycle)
            orders[n, reserved].extend(cycle)
    with (out/"timings.tsv").open("w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(("block", "records", "reserved", "order", "app", "cpu", "repeats", "elapsed_ns", "digest"))
        for block in range(blocks):
            rng.shuffle(cases)
            for n, reserved in cases:
                for position, app in enumerate(orders[n, reserved][block]):
                    elapsed, _ = invoke(out/app, n, reserved, repeats, digests[n])
                    w.writerow((block, n, int(reserved), position, app, cpu, repeats, elapsed, digests[n]))
                    timings[n, reserved][app].append(elapsed / repeats)
    for (n, reserved), series in sorted(timings.items()):
        for app in apps:
            ratios = [v / other for v, other in zip(series["vive"], series[app])]
            lo, _, hi = statistics.quantiles(ratios, method="inclusive")
            print(f"n={n} reserved={int(reserved)} {app}: {statistics.median(series[app])/1e6:.3f} ms; "
                  f"Vive/{app} {statistics.median(ratios):.3f}x [{lo:.3f}, {hi:.3f}]")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--controls-only", action="store_true", help="build and verify C++ and Rust, without timing")
    parser.add_argument("--verify-only", action="store_true")
    parser.add_argument("--vive-c", type=Path, help="pre-emitted C from the same checked export")
    parser.add_argument("--cpu", type=int, help="an available Linux CPU for timing")
    parser.add_argument("--blocks", type=int, default=24)
    parser.add_argument("--repeats", type=int, default=8)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    apps, audit = build(out, args.controls_only, args.vive_c)
    reference = None if args.controls_only or args.vive_c else CORE/".lake/build/bin/nativeC"
    verify(out, apps, audit, reference)
    if not (args.controls_only or args.verify_only):
        if args.cpu is None:
            parser.error("--cpu is required to time")
        measure(out, apps, args.cpu, args.blocks, args.repeats)
