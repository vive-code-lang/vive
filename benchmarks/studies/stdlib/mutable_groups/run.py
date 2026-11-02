"""Count the original marked mutable adjacent-group traversals and check their full tapes."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import json
import lzma
import os
from pathlib import Path
import platform
import re
import subprocess
import tempfile
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import FIXED, HERE, JOINED, PREVIOUS, ROOT, SOURCES, TRACE_SOURCES, build, trace_clients

MAX = 2**64 - 1
FIELDS = ("n", "mask", "kind", "alternate", "limit")
FIXED_FIELDS = ("n", "width", "kind", "alternate")
TAPES = {"groups": ("original.tsv",), "splits": ("original-splits.tsv", "original-fixed.tsv"),
         "takes": ("original-takes.tsv",)}


def quick_case(family, stage, row):
    if stage == FIXED:
        return tuple(row[k] for k in FIXED_FIELDS) == (4096, 8, 0, 0)
    n, mask, kind, side, limit = (row[k] for k in FIELDS)
    if family == "groups":
        return stage in (PREVIOUS, JOINED) and (n, mask, kind, side) in (
            (65536, 0, 6, 0), (65536, 0, 6, 1), (4096, 7, 7, 1))
    if family == "splits":
        return stage in ("predicate-split-cost", "predicate-selected-cost") and (
            n == 65536 and kind == 0 and side == 0 and mask in (0, 7, MAX))
    return n == 65536 and ((kind, mask, limit) in ((8, 8, 1), (10, 8, 1), (13, 1, MAX)))


def rows(family, full):
    for tape in TAPES[family]:
        with (HERE / tape).open() as file:
            for row in csv.DictReader(file, delimiter="\t"):
                stage = row.pop("stage")
                values = {key: int(value) for key, value in row.items()}
                if full or quick_case(family, stage, values):
                    yield stage, values


def check_traces(family, clients):
    observations = {}
    for kind, product in clients:
        arity, selector = (10, 2) if kind == "words" else (7, 1)
        tape = kind if family == "groups" else family + "-" + kind
        lines = [line.split(maxsplit=arity) for line in
                 lzma.decompress((HERE / "fixtures" / (tape + ".tsv.xz")).read_bytes()).splitlines()]
        wire = b"".join(b" ".join(line[:arity]) + b"\n" for line in lines)
        expected = [line[arity] for line in lines]
        for arm in ("release", "rust"):
            actual = subprocess.check_output([product / arm], input=wire).splitlines()
            if actual != expected:
                raise ValueError(f"{kind} {arm} changed the original complete trace")
        counts = Counter(line[selector] for line in lines)
        observation = {"kind_rows": {k.decode(): v for k, v in sorted(counts.items())},
                       "complete_rows": len(lines)}
        if kind == "owners":
            words = [row.split() for row in expected]
            observation["original_releases"] = sum(len(row) - 3 for row in words)
            observation["physical_setup_refusals"] = sum(row[0] == b"0" for row in words)
        observations[kind] = observation
    return observations


def count(task):
    stage, values, arm, client, raw = task
    fields = FIXED_FIELDS if stage == FIXED else FIELDS
    args = [str(values[key]) for key in fields]
    name = "-".join([stage, *args, arm])
    counter = raw / (name + ".callgrind")
    proc = subprocess.run(["valgrind", "--tool=callgrind", "--instr-atstart=no",
                           "--callgrind-out-file=" + str(counter), client, arm, *args],
                          capture_output=True, check=True)
    (raw / (name + ".stdout")).write_bytes(proc.stdout)
    (raw / (name + ".stderr")).write_bytes(proc.stderr)
    digest = int(proc.stdout)
    instructions = int(re.search(r"^totals:\s+(\d+)", counter.read_text(), re.MULTILINE)[1])
    if digest != values["digest"] or instructions <= 0:
        raise ValueError(f"{name}: wrong marked output {digest}, {instructions}")
    return {"stage": stage, **{key: values[key] for key in fields}, "arm": arm,
            "digest": digest, "Ir": instructions, "original_Ir": values[arm]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--family", choices=TAPES, default="groups")
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/mutable-groups")
    parser.add_argument("--full", action="store_true", help="replay every original cell and source alternative for this family")
    parser.add_argument("--original-products", type=Path, help="run an installed original product packet")
    parser.add_argument("--raw-dir", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    args = parser.parse_args()
    args.cache = args.cache.resolve()
    args.cache.mkdir(parents=True, exist_ok=True)
    selected = list(rows(args.family, args.full))
    stages = list(dict.fromkeys(stage for stage, _ in selected))
    if args.original_products:
        original = args.original_products.resolve()
        programs = {stage: original / stage / "client" for stage in stages}
        traces = [(kind, original / (TRACE_SOURCES[args.family][1] + "-" + kind)) for kind in ("words", "owners")]
    else:
        programs = {stage: build(args.cache, stage, args.cc, args.rustc, args.lake) for stage in stages}
        traces = trace_clients(args.cache, args.family, args.cc, args.rustc, args.lake)
    observed = check_traces(args.family, traces)
    with tempfile.TemporaryDirectory(dir=args.cache) as scratch:
        raw = args.raw_dir.resolve() if args.raw_dir else Path(scratch)
        raw.mkdir(parents=True, exist_ok=True)
        tasks = [(stage, values, arm, programs[stage], raw) for stage, values in selected for arm in ("vive", "rust")]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            samples = list(pool.map(count, tasks))
    result = {"family": args.family, "metric": "marked Callgrind guest instructions", "product": "original installed" if
              args.original_products else "source reissued", "system": platform.platform(),
              "valgrind": subprocess.check_output(["valgrind", "--version"], text=True).strip(),
              "stages": {stage: SOURCES[stage]["source"] for stage in stages}, "traces": observed,
              "exact_original_counts": sum(s["Ir"] == s["original_Ir"] for s in samples),
              "samples": samples}
    if not args.original_products:
        result["cc"] = subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0]
        result["rustc"] = subprocess.check_output([args.rustc, "--version"], text=True).strip()
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{len(samples)} marked observations, {result['exact_original_counts']} exact historical Ir; "
          f"{observed['words']['complete_rows']} complete word and {observed['owners']['complete_rows']} owner traces")
    if not args.full:
        for s in samples:
            print(s["stage"], s["arm"], s["n"], s.get("mask", s.get("width")), s["kind"], s["alternate"], s["Ir"])


if __name__ == "__main__":
    main()
