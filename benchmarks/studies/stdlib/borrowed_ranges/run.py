"""Run the original disjoint-range and indexed-row marks with complete caller tapes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
import lzma
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from products import HERE, ROOT, SOURCES, TRACE_ROLES, build, traces


def inputs(family, full):
    reports = json.loads(gzip.decompress((HERE / "original.json.gz").read_bytes()))
    for role, report in reports.items():
        if SOURCES[role]["family"] != family:
            continue
        for row in report["rows"]:
            if family == "disjoint":
                quick = row["n"] == 65536 and row["case"] in ("gapped-eight", "inside-empty")
                args = [row["n"], *row["ranges"], row["nested"]]
                shape = row["case"] + ("-nested" if row["nested"] else "-root")
            else:
                quick = row["n"] == 65536 and row["width"] == 8 and row["kind"] in (4, 8, 10)
                args = [row[key] for key in ("n", "width", "kind", "alternate")]
                shape = "width-{}-kind-{}-side-{}".format(*args[1:])
            if full or quick:
                yield role, row, shape, args


def check_trace(role, product):
    family = SOURCES[role]["family"]
    if family == "disjoint":
        file, arity = "disjoint", 10
    elif role == "chunk-rows-shared-settled":
        file, arity = role, 8
    else:
        file, arity = "chunk-rows-mutable-owners", 7
    lines = [line.split(maxsplit=arity) for line in
             lzma.decompress((HERE / "fixtures" / (file + ".tsv.xz")).read_bytes()).splitlines()]
    if role == "mutable-end-owners":
        lines = [line for line in lines if int(line[2]) < 8]
    wire = b"".join(b" ".join(line[:arity]) + b"\n" for line in lines)
    expected = [line[-1] for line in lines]
    for arm in ("release", "rust"):
        actual = subprocess.check_output([product / arm], input=wire).splitlines()
        if actual != expected:
            raise ValueError(f"{role} {arm} changed the original complete history")
    observations = {"rows": len(expected)}
    if role != "chunk-rows-shared-settled":
        observations["original_releases"] = sum(len(row.split()) - 3 for row in expected)
    return observations


def count(task):
    role, row, shape, args, arm, client, raw = task
    stem = f"{role}-{row['n']}-{shape}-{arm}"
    path = raw / (stem + ".callgrind")
    job = subprocess.run(["valgrind", "--tool=callgrind", "--instr-atstart=no",
                          "--callgrind-out-file=" + str(path), client, arm, *map(str, args)],
                         capture_output=True, check=True)
    (raw / (stem + ".stdout")).write_bytes(job.stdout)
    (raw / (stem + ".stderr")).write_bytes(job.stderr)
    actual = int(re.search(r"^totals:\s+(\d+)", path.read_text(), re.MULTILINE)[1])
    digest = int(job.stdout)
    if digest != row["digest"] or actual <= 0:
        raise ValueError(f"{stem} changed the original checked output")
    return {"stage": role, "n": row["n"], "shape": shape, "args": args, "arm": arm,
            "Ir": actual, "original_Ir": row[arm], "digest": digest}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("family", choices=("disjoint", "indexed"))
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/borrowed-ranges")
    p.add_argument("--full", action="store_true")
    p.add_argument("--original-products", type=Path)
    p.add_argument("--raw-dir", type=Path)
    p.add_argument("--output", type=Path)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--cc", default=os.environ.get("CC", "clang"))
    p.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    p.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    args = p.parse_args()
    cache = args.cache.resolve()
    cache.mkdir(parents=True, exist_ok=True)
    tape = list(inputs(args.family, args.full))
    roles = list(dict.fromkeys(role for role, *_ in tape))
    if args.original_products:
        original = args.original_products.resolve()
        name = "runner" if args.family == "disjoint" else "client"
        products = {role: original / role / name for role in roles}
        trace_products = {role: original / role for role in TRACE_ROLES[args.family]}
    else:
        products = {role: build(cache, role, args.cc, args.rustc, args.lake) for role in roles}
        trace_products = {role: traces(cache, role, args.cc, args.rustc, args.lake)
                          for role in TRACE_ROLES[args.family]}
    observations = {role: check_trace(role, product) for role, product in trace_products.items()}
    with tempfile.TemporaryDirectory(dir=cache) as scratch:
        raw = args.raw_dir.resolve() if args.raw_dir else Path(scratch)
        raw.mkdir(parents=True, exist_ok=True)
        jobs = [(role, row, shape, values, arm, products[role], raw) for role, row, shape, values in tape
                for arm in ("vive", "rust")]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            samples = list(pool.map(count, jobs))
    exact = sum(s["Ir"] == s["original_Ir"] for s in samples)
    result = {"family": args.family, "product": "original installed" if args.original_products else "source reissued",
              "system": platform.platform(), "valgrind": subprocess.check_output(["valgrind", "--version"], text=True).strip(),
              "traces": observations, "exact_original_counts": exact, "samples": samples}
    if not args.original_products:
        result["cc"] = subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0]
        result["rustc"] = subprocess.check_output([args.rustc, "--version"], text=True).strip()
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{len(samples)} marked observations, {exact} exact historical Ir, {observations}")
    if not args.full:
        for sample in samples:
            print(sample["stage"], sample["shape"], sample["arm"], sample["Ir"])


if __name__ == "__main__":
    main()
