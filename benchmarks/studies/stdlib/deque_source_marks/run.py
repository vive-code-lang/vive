#!/usr/bin/env python3
"""Run one measured deque source with its original scopes, or regrade the original Callgrind files."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import gzip
import json
import os
from pathlib import Path
import platform
import subprocess
import tarfile
import tempfile

from oracle import digest
from prepare import HERE, ROOT, arguments, base, graph, module, products

SCOPED = module(ROOT / "core/bench/owned-vector/scoped_ir.py")


@cache
def original():
    with gzip.open(HERE / "original.json.gz", "rt") as source:
        return json.load(source)


def quick(stage, row):
    if row["scope"] != "marked":
        return row["kind"] == "owner" and row["shape"] == "alternating" and row["argv"][0] == "4096"
    if "rotation" in stage:
        return row["argv"][1] == "256" and row["shape"] == "full-coprime"
    fields = ["4096", "1", "17", "1"] if stage == "paired-cost" else ["4096", "1", "1", "2"]
    return row["argv"][1:] == fields


def counters(path, row):
    return SCOPED.read(path, ["xatu_filter"] if row["scope"] == "whole" else [])


def check_edges(rows):
    region = {}
    for row in rows:
        if row["scope"] == "marked":
            continue
        key = (row["kind"], row["arm"], row["shape"], tuple(row["argv"]))
        region.setdefault(key, {})[row["scope"]] = row
    for key, pair in region.items():
        if pair["whole"]["edges"]["xatu_filter"] != pair["region"]["Ir"]:
            raise ValueError(f"The predicate edge differs from the independent worker mark for {key}")
    return len(region)


def recorded(selected):
    result = {}
    with tempfile.TemporaryDirectory() as temporary, tarfile.open(HERE / "original-traces.tar.gz") as tape:
        out = Path(temporary)
        for stage in selected:
            rows = []
            for row in original()[stage]["records"]:
                path = out / row["name"]
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(tape.extractfile(stage + "/" + row["name"]).read())
                pid, ir, edges = counters(path, row)
                expected = digest(stage, row)
                if (pid, ir, edges, expected) != (row["pid"], row["Ir"], row.get("edges", {}), row["digest"]):
                    raise ValueError((stage, row["name"], pid, ir, edges, expected))
                rows.append(dict(row, edges=edges))
            result[stage] = dict(records=rows, matched_edges=check_edges(rows), exact_original_Ir=len(rows))
    return result


def measure(args, stage, built, folder, original_row, placement):
    row = original_row
    path = folder / row["name"]
    path.parent.mkdir(parents=True, exist_ok=True)
    if row["scope"] == "marked":
        options = ["--instr-atstart=no"]
        client = placement[1] if placement else built / "client"
    else:
        symbol = "vive_retained" if row["scope"] == "whole" else "xatu_filter"
        options = ["--collect-atstart=no", "--toggle-collect=" + symbol]
        client = built / row["kind"] / row["arm"]
    argv = [args.valgrind, "--tool=callgrind", "--quiet", *options, "--callgrind-out-file=" + str(path), client, *row["argv"]]
    env = os.environ if row["scope"] == "marked" else os.environ | {"LD_BIND_NOW": "1"}
    output = subprocess.check_output(argv, cwd=placement[0] if placement else None, env=env)
    expected = digest(stage, row)
    if int(output) != expected or row["digest"] != expected:
        raise ValueError((stage, row["name"], output, expected))
    pid, ir, edges = counters(path, row)
    return dict(row, pid=pid, Ir=ir, edges=edges, original_Ir=row["Ir"], digest=expected)


def run_stage(args, stage, folder):
    built = products(args, stage)
    rows = original()[stage]["records"]
    selected = [r for r in rows if args.full or quick(stage, r)]
    program_name_bytes = original()[stage].get("program_name_bytes")
    with tempfile.TemporaryDirectory() as temporary, ThreadPoolExecutor(max_workers=args.jobs) as pool:
        placement = None
        if program_name_bytes:
            size = program_name_bytes if args.program_name_bytes is None else args.program_name_bytes
            if not 3 <= size <= 257:
                raise ValueError("The relative executable name must be 3 to 257 bytes long")
            name = "p" * (size - 2)
            (Path(temporary) / name).symlink_to(built / "client")
            placement = (temporary, "./" + name)
        fresh = list(pool.map(lambda row: measure(args, stage, built, folder, row, placement), selected))
    checks = built / "checks.json"
    qualification = {}
    if checks.is_file():
        qualification = {k: len(v) for k, v in json.loads(checks.read_text()).items()}
    return dict(records=fresh, exact_original_Ir=sum(r["Ir"] == r["original_Ir"] for r in fresh),
                matched_edges=check_edges(fresh), build_qualification=qualification,
                program_name_bytes=size if program_name_bytes else None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["recorded", "all", *original()])
    parser.add_argument("--full", action="store_true", help="use every original input, arm and region")
    parser.add_argument("--jobs", type=int, default=1, help="concurrent deterministic instruction profiles")
    parser.add_argument("--valgrind", default="valgrind")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--program-name-bytes", type=int, help="override the original Rust rotation client name length")
    arguments(parser)
    args = parser.parse_args()
    folder = (args.artifacts or base(args.cache) / "observations" / args.stage).resolve()
    folder.mkdir(parents=True, exist_ok=True)
    if args.stage == "recorded":
        reports = recorded(original())
        source = "retained original Callgrind files"
    else:
        stages = list(original()) if args.stage == "all" else [args.stage]
        reports = {stage: run_stage(args, stage, folder / stage) for stage in stages}
        source = "fresh linked original-source programs"
    host = dict(machine=platform.machine(), system=platform.system(), processor=platform.processor())
    if source.startswith("fresh"):
        host.update(valgrind=subprocess.check_output([args.valgrind, "--version"], text=True).strip(),
                    clang=subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
                    rustc=subprocess.check_output([args.rustc, "--version"], text=True).strip())
    data = dict(source=source, host=host, original_roles={k:graph()["stages"][k] for k in reports},
                stages=reports, full=args.full or args.stage == "recorded")
    (folder / "report.json").write_text(json.dumps(data, indent=2) + "\n")
    total = sum(len(s["records"]) for s in reports.values())
    exact = sum(s["exact_original_Ir"] for s in reports.values())
    print(f"{args.stage}: {total} marked regions, {exact} exact original counts")


if __name__ == "__main__":
    main()
