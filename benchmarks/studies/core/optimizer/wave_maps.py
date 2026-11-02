"""Run the original ten WAVE layout-map histories at matched public entry alignment."""

import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
import platform
import random
import shutil
import statistics
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.optimizer import downstream
from benchmarks.studies.core.optimizer.probe import text_bytes

CLOCK = Path(__file__).resolve().parent / "history/layout-maps/clock.c"
CONTROL = ROOT / "benchmarks/cases/core/optimizer/opt_pcm"
SHAPES = tuple(f"{length}-{bits}" for length in ("short", "wide") for bits in (8, 16, 24, 32)) + ("refused", "mixed")


def output(argv):
    return subprocess.check_output([str(arg) for arg in argv], text=True).strip()


def run(argv):
    subprocess.run([str(arg) for arg in argv], check=True)


def build(args, out):
    out.mkdir(parents=True, exist_ok=True)
    x86 = platform.machine() in ("x86_64", "AMD64")
    cpu_flags = ["-march=x86-64-v3"] if x86 else ["-mcpu=native"]
    flags = ["-O3", "-fPIC", "-ffunction-sections", "-falign-functions=64", *cpu_flags]
    clock = out / "clock.o"
    clock_flags = ["-D_DARWIN_C_SOURCE"] if platform.system() == "Darwin" else []
    run([args.cc, "-std=c11", *flags, *clock_flags, "-c", CLOCK, "-o", clock])
    products = {}

    def link(name, obj):
        exe = out / name
        run([args.cxx, clock, obj, "-o", exe])
        entry, = [line for line in output(["nm", "-n", exe]).splitlines()
                  if line.split() and line.split()[-1] in ("vive_entry", "_vive_entry")]
        residue = int(entry.split()[0], 16) % 64
        if residue:
            raise ValueError(f"{name} public entry residue {residue}; expected alignment to 64 bytes")
        products[name] = {"executable": str(exe), "object_text_bytes": text_bytes(obj), "entry_address_mod64": residue}

    cpp = out / "clang-cpp.o"
    run([args.cxx, "-std=c++20", *flags, "-c", CONTROL / "baseline.cpp", "-o", cpp])
    link("clang-cpp", cpp)
    rust = out / "rust.o"
    run([args.rustc, "--edition=2021", "--crate-name=rifx_control", "--crate-type=lib", "--emit=obj",
         "-C", "opt-level=3", "-C", "panic=abort", "-C", "llvm-args=-align-all-functions=6",
         "-C", "target-cpu=" + ("x86-64-v3" if x86 else "native"), CONTROL / "baseline.rs", "-o", rust])
    link("rust", rust)
    revisions = {}
    cores = [("after", args.core)] if not args.before_core else [("before", args.before_core), ("after", args.core)]
    for arm, root in cores:
        core = root.resolve()
        revisions[arm] = output(["git", "-C", core, "rev-parse", "HEAD"])
        explicit = "import storage" in (core / "std/bit_reader_le.vive").read_text().splitlines()
        inputs = dict(downstream.inputs(ROOT, out / arm, explicit))
        argv = inputs["rifx_swap"]
        source = out / arm / "rifx_swap.c"
        with source.open("wb") as stream:
            subprocess.run([core / ".lake/build/bin/nativeC", *argv[:-1], "vive_entry"], stdout=stream, check=True)
        compilers = [("clang", args.cc, [])]
        if args.gcc:
            compilers += [("gcc", args.gcc, []), ("gcc-no-loop", args.gcc, ["-fno-tree-loop-vectorize"])]
        for label, compiler, extra in compilers:
            name = f"{label}-{arm}"
            obj = out / (name + ".o")
            run([compiler, "-std=c11", *flags, *extra, "-I", core / "runtime", "-c", source, "-o", obj])
            link(name, obj)
    tools = {"clang": output([args.cc, "--version"]).splitlines()[0],
             "clang++": output([args.cxx, "--version"]).splitlines()[0], "rustc": output([args.rustc, "-V"])}
    if args.gcc:
        tools["gcc"] = output([args.gcc, "--version"]).splitlines()[0]
    return {"source_revision": downstream.SOURCE, "issuers": revisions, "tools": tools,
            "target": platform.machine(), "flags": flags, "arms": products}


def measure(args, built):
    names = list(built["arms"])
    calls = 128 if args.check_only else args.calls or (8192 if args.full else 2048)
    blocks = 1 if args.check_only else args.blocks or (len(names) if args.full else 2)
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    rows = []
    for shape in args.shape or SHAPES:
        mode = SHAPES.index(shape)
        order = names.copy()
        random.Random(args.seed + mode).shuffle(order)
        expected = None
        for block in range(blocks):
            shift = block % len(order)
            for position, name in enumerate(order[shift:] + order[:shift], 1):
                elapsed, digest = map(int, output([built["arms"][name]["executable"], mode, calls]).split())
                if expected is None:
                    expected = digest
                elif digest != expected:
                    raise ValueError(f"{shape} {name} produced digest {digest}, expected {expected}")
                row = {"shape": shape, "block": block + 1, "position": position, "arm": name, "calls": calls, "digest": digest}
                if not args.check_only:
                    row["elapsed_ns"] = elapsed
                rows.append(row)
    report = {**built, "study": "optimizer-wave-layouts", "seed": args.seed, "cpu": args.cpu, "blocks": blocks,
              "check_only": args.check_only, "observations": rows}
    report["arms"] = {name: {key: value for key, value in arm.items() if key != "executable"}
                      for name, arm in built["arms"].items()}
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, default=Path(os.getenv("VIVE_BENCH_CORE", ROOT / "core")))
    parser.add_argument("--before-core", type=Path)
    parser.add_argument("--cc", default=shutil.which("clang-18") or "clang")
    parser.add_argument("--cxx", default=shutil.which("clang++-18") or "clang++")
    parser.add_argument("--gcc", default=shutil.which("gcc-13") or shutil.which("gcc-15"),
                        help="GNU C compiler for its ordinary and scalar-loop controls")
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--shape", action="append", choices=SHAPES, help="repeat to select original WAVE histories")
    parser.add_argument("--cpu", type=int, help="pin the clock and its children on Linux")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--full", action="store_true", help="8192 calls and one complete rotation of arm positions per shape")
    parser.add_argument("--blocks", type=int)
    parser.add_argument("--calls", type=int)
    parser.add_argument("--seed", type=int, default=20261102)
    parser.add_argument("--prepare-only", action="store_true")
    parser.add_argument("--built", type=Path, help="directory containing a prepared build.json")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.prepare_only and not args.out:
        parser.error("--prepare-only requires --out")
    if (args.calls is not None and args.calls < 1) or (args.blocks is not None and args.blocks < 1):
        parser.error("--calls and --blocks must be positive")
    with tempfile.TemporaryDirectory(prefix="vive-wave-layouts-") as scratch:
        out = args.out.resolve() if args.out else Path(scratch)
        out.mkdir(parents=True, exist_ok=True)
        built = json.loads((args.built / "build.json").read_text()) if args.built else build(args, out)
        if not args.built and args.out:
            (out / "build.json").write_text(json.dumps(built, indent=2) + "\n")
        if args.prepare_only:
            print(out / "build.json")
            return
        report = measure(args, built)
        if args.out:
            (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
        for shape in args.shape or SHAPES:
            per_arm = defaultdict(list)
            for row in report["observations"]:
                if row["shape"] == shape and "elapsed_ns" in row:
                    per_arm[row["arm"]].append(row["elapsed_ns"] / row["calls"])
            print(shape, " ".join(f"{name}={statistics.median(values):.2f}ns" for name, values in per_arm.items()))
        print(f"{len(report['observations'])} digest-matched WAVE observations")


if __name__ == "__main__":
    main()
