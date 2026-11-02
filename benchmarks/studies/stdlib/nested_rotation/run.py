#!/usr/bin/env python3
"""Count instructions during the outer mutable split and rotation of its right child."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
LEXICAL = Path("core/bench/typed-slice-loans/lexical")
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / LEXICAL))
from benchmarks.build import build_compiler, lake_for
from benchmarks.studies.stdlib.marked import event_totals
from benchmarks.studies.stdlib.source_marks import rust_188
from benchmarks.studies.stdlib.text_program import direct_programs
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core
from profile_rotation import checked_objects, link_client

PINS = {
    "historical": "58982583e11e74c59395f68988394822741f2623",
    "before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
    "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd",
}
FIELDS = ("n", "outer", "amount", "right", "boxed")
QUICK = {(4096, 0, 0, 0, 0), (4096, 0, 1, 0, 1),
         (65536, 16384, 24576, 1, 0), (65536, 16384, 49151, 1, 1)}


def cpp_objects(args, out):
    common = ROOT / "benchmarks/cases/stdlib/slices/std_slice_common"
    objects = []
    for owner, suffix in enumerate(("words", "boxes")):
        obj = out / (suffix + ".o")
        subprocess.run([args.cxx, "-O3", "-march=x86-64-v3", "-std=c++20", f"-DOWNER={owner}",
                        "-Dvive_rotate_case=vive_rotate_" + suffix, "-c", common / "rotate.cpp", "-o", obj], check=True)
        objects.append(obj)
    # The native API exposes a timer query as well. Keep its wall clock separate from the marked hook.
    clock = out / "clock.o"
    subprocess.run([args.cc, "-O3", "-Drotation_meter=wall_rotation_meter", "-I", ROOT / "benchmarks/native",
                    "-c", common / "clock.c", "-o", clock], check=True)
    return [*objects, clock]


def program(args, role, inputs):
    out = args.cache / "programs" / role
    with issuer_lock(out):
        if not (out / "client").is_file():
            with tempfile.TemporaryDirectory(dir=out.parent) as temp:
                product = Path(temp)
                if role == "cpp":
                    objects = cpp_objects(args, product)
                else:
                    issuer = "after" if role == "half-swap" else role
                    core = args.issuers.get(issuer) or prepare_core(args.repo, args.cache, PINS[issuer])
                    if not (core / ".lake/build/bin/nativeC").is_file():
                        with issuer_lock(core / ".lake/nativeC"):
                            build_compiler(core, lake_for(core, args.lake))
                    if role == "half-swap":
                        library = HERE / "half_swap.vive"
                    else:
                        source = args.cache / "libraries" / role
                        archive(args.repo, PINS[role], ["core/std/slice_rotate.vive"], source)
                        library = source / "core/std/slice_rotate.vive"
                    objects = checked_objects(product, core, library, inputs, args.cc)
                extra = ("-Clink-arg=-lstdc++",) if role == "cpp" else ()
                link_client(product, inputs, args.cc, args.rustc, objects, extra)
                product.rename(out)
    return out / "client"


def observe(role, client, original, raw):
    arm = "rust" if role == "rust" else "vive"
    operands = [str(original[k]) for k in FIELDS]
    prefix = raw / ("-".join(operands) + "-" + role)
    dump = prefix.with_suffix(".callgrind")
    command = ["valgrind", "--tool=callgrind", "--instr-atstart=no", "--callgrind-out-file=" + str(dump),
               client, arm, *operands]
    child = subprocess.run(command, capture_output=True)
    prefix.with_suffix(".stdout").write_bytes(child.stdout)
    prefix.with_suffix(".stderr").write_bytes(child.stderr)
    child.check_returncode()
    expected = original["actors"][arm]["stdout"]
    if child.stdout != expected.encode():
        raise ValueError(f"{prefix.name} returned {child.stdout!r}, expected {expected!r}")
    events = event_totals(dump.read_text().splitlines())
    return {**{k: original[k] for k in FIELDS}, "role": role, "Ir": events["Ir"], "stdout": expected}


def regrade(rows):
    """Reconstruct the complete original digest from the unrotated word order."""
    for row in rows:
        n, outer, amount, right, _ = (row[k] for k in FIELDS)
        cut = n - outer - amount if right else amount
        ranges = (range(outer + cut, outer, -1), range(n, outer + cut, -1), range(outer, 0, -1))
        digest = 7
        for segment in ranges:
            for word in segment:
                digest = (digest * 33 + word) & ((1 << 64) - 1)
        if any(a["stdout"] != f"{digest}\n" for a in row["actors"].values()):
            raise ValueError(f"retained rotation output disagrees with the independent digest for {row}")


def measured(args, original, output):
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    args.issuers = {role: Path(path).resolve() for role, path in (s.split("=", 1) for s in args.issuer)}
    args.rustc = rust_188(args.rustc)
    inputs = args.cache / "inputs"
    with issuer_lock(inputs):
        if not inputs.is_dir():
            archive(args.repo, PINS["historical"],
                    [str(LEXICAL / name) for name in ("rotation_cost.vive.in", "rotation_meter.c", "rotation_meter.rs")], inputs)
    roles = {
        "historical": ("historical",),
        "shipping": ("before", "after", "cpp"),
        "half-control": ("after", "half-swap"),
        "elapsed": ("before", "after", "cpp", "half-swap"),
    }[args.mode]
    programs = {role: program(args, role, inputs / LEXICAL) for role in roles}
    programs["rust"] = programs["historical" if args.mode == "historical" else "after"]
    if args.mode == "elapsed":
        from benchmarks.studies.stdlib.nested_rotation.clocks import measure
        return measure(args, original, programs, inputs / LEXICAL, output)
    rows = original["rows"]
    if args.mode == "half-control":
        rows = [r for r in rows if 2 * r["amount"] == r["n"] - r["outer"]]
    if not args.full:
        rows = [r for r in rows if tuple(r[k] for k in FIELDS) in QUICK]
    raw = output / "raw"
    raw.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="rot-", dir="/tmp") as folder:
        if args.placement == "original":
            programs = direct_programs(Path(folder), {r: (p, original["argv0_bytes"]) for r, p in programs.items()})
        samples = [(role, client, row) for row in rows for role, client in programs.items()]
        with ThreadPoolExecutor(max_workers=args.jobs) as workers:
            rows = list(workers.map(lambda s: observe(*s, raw), samples))
    return {"source": original["source"], "metric": original["metric"], "issuers": {r: PINS[r] for r in roles if r in PINS},
            "mode": args.mode, "placement": args.placement, "full": args.full, "rows": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--shipping", dest="mode", action="store_const", const="shipping",
                      help="compare the two frozen compilers, Clang++ and Rust")
    mode.add_argument("--half-control", dest="mode", action="store_const", const="half-control",
                      help="compare the shipped three reversals with a checked swap of equal halves")
    mode.add_argument("--elapsed", dest="mode", action="store_const", const="elapsed",
                      help="time the two directions of a one-resident shift and the half rotation")
    mode.add_argument("--regrade", dest="mode", action="store_const", const="regrade",
                      help="reconstruct all 64 recorded output frames")
    parser.set_defaults(mode="historical")
    parser.add_argument("--repo", type=Path, default=Path(os.environ.get("VIVE_BENCH_CHECKOUT", ROOT)))
    parser.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / "vive-nested-rotation")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--issuer", action="append", default=[], metavar="ROLE=CORE")
    parser.add_argument("--lake", default=os.environ.get("LAKE"))
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC"))
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--blocks", type=int, default=8)
    parser.add_argument("--calls", type=int, default=4)
    parser.add_argument("--seed", type=int, default=20261102)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--sibling", type=int, help="omit clock blocks in which this SMT sibling accrued busy ticks")
    parser.add_argument("--placement", choices=("original", "build"), default="original",
                        help="match the historical Rust argv[0] allocation or use the full build path")
    parser.add_argument("--full", action="store_true", help="use all applicable original operand tuples")
    args = parser.parse_args()
    with gzip.open(HERE / "original.json.gz", "rt") as source:
        original = json.load(source)
    args.cache = args.cache.resolve()
    output = args.artifacts or args.cache / args.mode / ("full" if args.full else "quick")
    output.mkdir(parents=True, exist_ok=True)
    if args.mode == "regrade":
        regrade(original["rows"])
        result = original
    else:
        result = measured(args, original, output)
    (output / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    units = "inputs" if args.mode in ("regrade", "elapsed") else "marked calls"
    print(f"{len(result['rows'])} rotation {units} in {output}")


if __name__ == "__main__":
    main()
