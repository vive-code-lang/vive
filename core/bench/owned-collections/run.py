"""Check and time native owned deques, hash maps and sets on one Linux CPU."""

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
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from oracle import MASK, digest, expected_payloads

CORE = HERE.parents[1]
SHARED = HERE.parent / "owned-vector"  # identical production clock and untimed glibc hooks
KINDS = ("deque", "map", "set")
CASES = (("deque", False), ("map", False), ("map", True), ("set", False), ("set", True))
SIZES = (4096, 65536)
SEED = 20261026


def run(*cmd, **kw):
    return subprocess.run(cmd, check=True, text=True, **kw)


def output(*cmd):
    return run(*cmd, stdout=subprocess.PIPE).stdout


def build(out, controls_only):
    cc, cxx, rust = (os.getenv(k, default) for k, default in
                     (("CC", "clang"), ("CXX", "clang++"), ("RUSTC", "rustc")))
    linux = platform.system() == "Linux"
    x86 = platform.machine() == "x86_64"
    cflags = ["-O3", *(["-march=x86-64-v3"] if x86 else [])]
    rflags = ["--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Cpanic=abort",
              *(["-Ctarget-cpu=x86-64-v3"] if x86 else [])]
    libs = ["-pthread", "-lm", *(["-ldl"] if linux else [])]
    audit = linux and platform.libc_ver()[0] == "glibc"
    run(cxx, *cflags, "-std=c++20", "-c", HERE/"collections.cpp", "-o", out/"cpp.o")
    run(rust, *rflags, HERE/"collections.rs", "-o", out/"librust.a")
    if audit:
        run(cc, *cflags, "-std=c11", "-c", SHARED/"alloc_audit.c", "-o", out/"audit.o")
    backend = None
    apps = ("cpp", "rust") if controls_only else ("cpp", "rust", "vive")
    if not controls_only:
        run("lake", "build", "nativeC", cwd=CORE)
        backend = CORE/".lake/build/bin/nativeC"
    for kind in KINDS:
        objects = {"cpp": (cxx, out/"cpp.o"), "rust": (cc, out/"librust.a")}
        if backend:
            unit = out/f"{kind}.c"
            unit.write_text(output(backend, "export", HERE/f"{kind}.vive", f"{kind}_run", f"vive_owned_{kind}"))
            run(cc, *cflags, "-std=c11", "-DVIVE_OBSERVE=0", "-I", CORE/"runtime", "-c", unit, "-o", out/f"{kind}.o")
            objects["vive"] = (cc, out/f"{kind}.o")
        for app, (linker, obj) in objects.items():
            kernel = f"vive_owned_{kind}" if app == "vive" else f"run_{kind}"
            for instrumented in ([False, True] if audit else [False]):
                flags = ["-DOWNED_ALLOC_AUDIT=1"] if instrumented else []
                run(cc, *cflags, "-std=c11", "-DKERNEL=" + kernel, *flags, "-c", SHARED/"driver.c", "-o", out/"driver.o")
                name = f"{kind}-{app}" + ("-audit" if instrumented else "")
                run(linker, out/"driver.o", *([out/"audit.o"] if instrumented else []), obj, *libs, "-o", out/name)
    macros = run(cxx, "-std=c++20", "-dM", "-E", "-x", "c++", "-", input="#include <version>\n",
                 capture_output=True).stdout.splitlines()
    info = {
        "system": platform.platform(), "libc": platform.libc_ver(),
        "cpu": (next((line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                      if line.startswith("model name")), None) if linux else platform.machine()),
        "c_compiler": output(cc, "--version").splitlines()[0], "cxx_compiler": output(cxx, "--version").splitlines()[0],
        "cxx_library": [l for l in macros if l.split()[1] in ("_GLIBCXX_RELEASE", "__GLIBCXX__", "_LIBCPP_VERSION")],
        "rust_compiler": output(rust, "--version", "--verbose").strip(), "c_flags": cflags, "rust_flags": rflags,
        "histories": False, "clock": "CLOCK_MONOTONIC", "seed": SEED,
    }
    (out/"environment.json").write_text(json.dumps(info, indent=2) + "\n")
    return apps, audit, backend


def invoke(exe, n, reserved, repeated, expected):
    result = run(exe, str(n), str(int(reserved)), str(repeated), capture_output=True)
    observed, duration = map(int, result.stdout.split())
    if observed != (expected * repeated & MASK):
        raise ValueError(f"{exe.name}: {n=} {reserved=} {observed=}, expected {expected} per invocation")
    return duration, result.stderr


def verify(out, apps, audit, backend):
    audits = []
    for n in (0, 1, 2, 4, 5, 9, 33, *SIZES):
        expected = {kind: digest(kind, n) for kind in KINDS}
        for kind, reserved in CASES:
            want = expected[kind]
            if backend and n <= 33:
                ref = json.loads(output(backend, "reference", HERE/f"{kind}.vive", f"{kind}_run", str(n), str(int(reserved))))
                if ref != {"status": "ok", "result": want}:
                    raise ValueError(f"reference {kind} {n=} {reserved=}: {ref}, expected {want}")
            for app in apps:
                program = out/f"{kind}-{app}"
                invoke(program, n, reserved, 1, want)
                if audit and n in (33, SIZES[-1]):
                    _, counts = invoke(program.with_name(program.name + "-audit"), n, reserved, 1, want)
                    malloc, calloc, initial_reallocs, frees, resizes, sized = map(int, counts.split())
                    allocated = malloc + calloc + initial_reallocs
                    required = expected_payloads(kind, n)
                    if allocated != frees or sized < required:
                        raise ValueError(f"{program.name} {n=} {reserved=}: {counts.strip()}, expected {required} payloads")
                    audits.append((kind, n, int(reserved), app, required, sized, allocated, frees, resizes, malloc, calloc, initial_reallocs))
    if audits:
        with (out/"allocations.tsv").open("w") as f:
            w = csv.writer(f, delimiter="\t", lineterminator="\n")
            w.writerow(("case", "records", "reserved", "app", "expected_payloads", "16_byte_allocations",
                        "allocations", "frees", "reallocations", "malloc", "calloc", "realloc_null"))
            w.writerows(audits)
    print(f"All five cases match the Python oracle at nine sizes: {', '.join(apps)}." +
          (" The seven smallest sizes also match the Vive interpreter." if backend else ""), flush=True)


def measure(out, apps, cpu, blocks, repeats):
    if platform.system() != "Linux" or blocks < 6 or blocks % 6:
        raise ValueError("Use Linux and a positive multiple of six blocks for balanced execution order.")
    os.sched_setaffinity(0, {cpu})
    rng = random.Random(SEED)
    cases = [(kind, reserve, n) for kind, reserve in CASES for n in SIZES]
    expected = {(kind, n): digest(kind, n) for kind in KINDS for n in SIZES}
    orders = {case: [] for case in cases}
    timings = {case: {app: [] for app in apps} for case in cases}
    for kind, reserve, n in cases:
        for app in apps:
            invoke(out/f"{kind}-{app}", n, reserve, repeats, expected[kind, n])
        for _ in range(blocks // 6):
            cycle = list(itertools.permutations(apps))
            rng.shuffle(cycle)
            orders[kind, reserve, n].extend(cycle)
    with (out/"timings.tsv").open("w", buffering=1) as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(("block", "case", "records", "reserved", "order", "app", "cpu", "repeats", "elapsed_ns", "digest"))
        for block in range(blocks):
            rng.shuffle(cases)
            for kind, reserve, n in cases:
                for pos, app in enumerate(orders[kind, reserve, n][block]):
                    ns, _ = invoke(out/f"{kind}-{app}", n, reserve, repeats, expected[kind, n])
                    w.writerow((block, kind, n, int(reserve), pos, app, cpu, repeats, ns, expected[kind, n]))
                    timings[kind, reserve, n][app].append(ns / repeats)
    for (kind, reserve, n), series in sorted(timings.items()):
        for app in apps:
            ratios = [a / b for a, b in zip(series["vive"], series[app])]
            lo, _, hi = statistics.quantiles(ratios, method="inclusive")
            print(f"{kind} {n=} reserved={int(reserve)} {app}: {statistics.median(series[app])/1e6:.3f} ms; "
                  f"Vive/{app} {statistics.median(ratios):.3f} [{lo:.3f}, {hi:.3f}]")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--controls-only", action="store_true", help="build and verify only C++ and Rust; no timings")
    p.add_argument("--verify-only", action="store_true")
    p.add_argument("--cpu", type=int)
    p.add_argument("--blocks", type=int, default=24)
    p.add_argument("--repeats", type=int, default=8)
    args = p.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    apps, audit, backend = build(out, args.controls_only)
    verify(out, apps, audit, backend)
    if not (args.controls_only or args.verify_only):
        if args.cpu is None:
            p.error("--cpu is required for timing")
        measure(out, apps, args.cpu, args.blocks, args.repeats)
