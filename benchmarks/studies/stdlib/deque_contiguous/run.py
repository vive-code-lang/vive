"""Measure the original in-place deque normalization on a prepared ring."""
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from pathlib import Path
import argparse
import json
import os
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.optimizer.instructions import guest_instructions
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core

ORIGINAL = json.loads((HERE / "original.json").read_text())


def prepare(args):
    args.cache = args.cache.resolve()
    core = args.core or prepare_core(args.repo, args.cache, ORIGINAL["compiler"])
    exe = core / ".lake/build/bin/nativeC"
    if not args.core:
        with issuer_lock(core.parent):
            if not exe.is_file():
                subprocess.run([args.lake, "build", "nativeC"], cwd=core, check=True)
    programs = {}
    tools = {name: subprocess.check_output([getattr(args, name), "--version"], text=True).splitlines()[0]
             for name in ("cc", "rustc")}
    for role, pins in ORIGINAL["programs"].items():
        out = args.cache / role
        out.mkdir(parents=True, exist_ok=True)
        program = out / "client"
        record = {"role": role, "source": pins["source"], "compiler": ORIGINAL["compiler"],
                  "runtime": pins["runtime"], "tools": tools}
        receipt = out / "build.json"
        if not program.is_file() or not receipt.is_file() or json.loads(receipt.read_text()) != record:
            tree = out / "source"
            archive(args.repo, pins["source"], ["core/std", "core/bench/deque-contiguous",
                    "core/bench/typed-slice-loans/lexical/rotation_meter.c"], tree)
            archive(args.repo, pins["runtime"], ["core/runtime"], out / "headers")
            runtime = out / "headers/core/runtime"
            fixture = tree / "core/bench/deque-contiguous"
            source = fixture / "measure.vive"
            unit = out / "contiguous.c"
            with unit.open("w") as generated:
                subprocess.run([exe, "export", source, "contiguous_words", "vive_contiguous_words",
                                "--trust-foreign-module", source], stdout=generated, check=True)
            meter = tree / "core/bench/typed-slice-loans/lexical/rotation_meter.c"
            for name, file in (("contiguous", unit), ("meter", meter)):
                subprocess.run([args.cc, "-O3", "-march=x86-64-v3", "-std=c11", "-I", runtime,
                                "-c", file, "-o", out / (name + ".o")], check=True)
            subprocess.run(["ar", "rcs", out / "libcontiguous.a", out / "contiguous.o", out / "meter.o"], check=True)
            subprocess.run([args.rustc, "--edition=2021", "-C", "opt-level=3", "-C", "target-cpu=x86-64-v3",
                            fixture / "measure.rs", "-L", out, "-l", "static=contiguous", "-o", program], check=True)
            receipt.write_text(json.dumps(record, indent=2) + "\n")
        programs[role] = program
    return programs, tools


def logical_order(n, front):
    digest = 7
    for values in (range(front, 0, -1), range(front + 1, n + 1)):
        for item in values:
            digest = (digest * 33 + item) % 2**64
    return digest


def measure(job, programs, out, check_only, valgrind):
    shape, role = job
    cap, n, front = shape["cap"], shape["n"], shape["front"]
    stem = out / f"{cap}-{shape['label']}-{role}"
    executable = programs["selected" if role == "rust" else role]
    argv = [executable, "rust" if role == "rust" else "vive", str(cap), str(n), str(front)]
    trace = stem.with_suffix(".callgrind")
    if not check_only:
        argv = [valgrind, "--tool=callgrind", "--instr-atstart=no", f"--callgrind-out-file={trace}", *argv]
    run = subprocess.run(argv, text=True, capture_output=True)
    stem.with_suffix(".stdout").write_text(run.stdout)
    stem.with_suffix(".stderr").write_text(run.stderr)
    expected = logical_order(n, front)
    if run.returncode or run.stdout.strip() != str(expected) or expected != shape["digest"]:
        raise RuntimeError(f"{stem.name} returned {run.stdout!r}, expected {expected}\n{run.stderr}")
    return {"cap": cap, "n": n, "front": front, "shape": shape["label"], "role": role,
            "digest": expected, "archived_ir": shape.get(role),
            "ir": None if check_only else guest_instructions(trace)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get(
        "VIVE_DEQUE_CONTIGUOUS_CACHE", ".research-cache/benchmarks/deque-contiguous")))
    parser.add_argument("--core", type=Path, help="already built frozen compiler's core directory")
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--valgrind", default="valgrind")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--shape", choices=sorted({r["label"] for r in ORIGINAL["shapes"]}))
    parser.add_argument("--full", action="store_true", help="run all seven 65,536-slot shapes")
    parser.add_argument("--all-sizes", action="store_true", help="include all 21 inputs from the original driver")
    parser.add_argument("--check-only", action="store_true", help="verify the drain order without instrumentation")
    parser.add_argument("--artifacts", type=Path, help="keep individual raw traces and output witnesses")
    parser.add_argument("--output", type=Path, help="save a machine-readable report")
    args = parser.parse_args()
    shapes = [s for s in ORIGINAL["shapes"] if args.all_sizes or s["cap"] == 65536]
    label = args.shape or (None if args.full or args.all_sizes else "full-half")
    shapes = [s for s in shapes if label is None or s["label"] == label]
    start = time.monotonic()
    programs, tools = prepare(args)
    prepared = time.monotonic()
    with tempfile.TemporaryDirectory() as temporary:
        out = args.artifacts or Path(temporary)
        out.mkdir(parents=True, exist_ok=True)
        runner = partial(measure, programs=programs, out=out, check_only=args.check_only, valgrind=args.valgrind)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            rows = list(pool.map(runner, [(s, role) for s in shapes for role in ("prior", "selected", "rust")]))
    elapsed = time.monotonic() - prepared
    for row in rows:
        cost = "" if args.check_only else f" {row['ir']:,} Ir"
        print(f"{row['cap']} {row['shape']} {row['role']}{cost}")
    print(f"Verified {len(shapes)} ring shapes and {len(rows)} arm observations in {elapsed:.2f} s.")
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        result = {"metric": "Callgrind guest Ir inside make_contiguous", "tools": tools,
                  "prepare_seconds": prepared - start, "run_seconds": elapsed, "rows": rows}
        args.output.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
