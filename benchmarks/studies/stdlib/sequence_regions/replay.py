"""Observe complete owning collection calls and their separately marked extension or resize."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import gzip
import json
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare import ROOT, SOURCES, products

sys.path.insert(0, str(ROOT / "core/bench/owned-vector"))
from scoped_ir import read

OPERATIONS = ("empty", "one-spare", "middle-spare", "middle-relocate", "whole-relocate")


def jobs(edition, directory, all_inputs):
    with gzip.open(HERE / "source/original-fields.json.gz", "rt") as source:
        rows = json.load(source)[edition]
    kind = SOURCES[edition]["kind"]
    if kind.startswith("resize"):
        controls = json.loads((directory / "controls.json").read_text())
        digests = {(name, n, cap, pivot, target, method): digest
                   for name, _, n, cap, pivot, target, method, digest in controls}
        for row in rows:
            name = row["collection"] + "-" + row["payload"]
            args = [int(row[k]) for k in ("n", "capacity", "pivot", "target")]
            method = int(row["method"] == "resize_with")
            if not all_inputs and (row["collection"] != "vector" or row["operation"] != "grow-spare"
                                   or args[0] != 4096 or method != 0):
                continue
            digest = digests[(name, *args, method)]
            for role in ("vive", "rust", "cpp"):
                yield (directory / name / role, [*args, method], digest, "vive_resize", "resize_work",
                       int(row[role + "_whole"]), int(row[role + "_resize"]), dict(row, role=role))
    else:
        nested = directory / "products" if kind == "scalar" else directory
        controls = json.loads((nested / "controls.json").read_text())
        for row in rows:
            payload = row.get("payload", "word")
            n = int(row["n"])
            op = OPERATIONS.index(row["operation"])
            if not all_inputs and (n != 4096 or row["operation"] != "middle-spare"):
                continue
            role = row["role"]
            if kind == "scalar" and role == "scalar":
                exe = directory / "initialized/word/checked/ordinary"
            else:
                exe = nested / payload / role / "ordinary"
            yield (exe, [n, op], controls[payload][f"{n}/{op}"], "vive_within", "within_work",
                   int(row["whole"]), int(row["extend"]), dict(row, payload=payload))


def observe(indexed, directory):
    index, (exe, args, digest, outer, inner, old_whole, old_region, case) = indexed
    measured = {}
    for scope, symbol in (("whole", outer), ("region", inner)):
        path = directory / f"{index:04d}-{scope}.callgrind"
        argv = ["valgrind", "--tool=callgrind", "--quiet", "--collect-atstart=no",
                "--toggle-collect=" + symbol, "--callgrind-out-file=" + str(path), exe, *map(str, args)]
        output = subprocess.check_output(argv, text=True, env={**os.environ, "LD_BIND_NOW": "1"})
        if int(output) != int(digest):
            raise ValueError((exe, args, int(output), digest))
        pid, count, edges = read(path, [inner] if scope == "whole" else [])
        measured[scope] = count
        if scope == "whole":
            measured["inclusive_worker_edge"] = edges[inner]
    if measured["inclusive_worker_edge"] != measured["region"]:
        raise ValueError((exe, args, measured))
    numeric = {"whole", "extend", "vive_whole", "vive_resize", "cpp_whole", "cpp_resize",
               "rust_whole", "rust_resize"}
    return {"input": {k: v for k, v in case.items() if k not in numeric},
            "digest": int(digest), "original_whole": old_whole, "original_region": old_region,
            **measured}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("edition", choices=SOURCES)
    parser.add_argument("--all", action="store_true", help="run every original input, role and marker")
    parser.add_argument("--first-source", action="store_true", help="use the preceding captured word/owner self-extension edition")
    parser.add_argument("--products", type=Path, help="supplied original layout with complete guarded controls")
    parser.add_argument("--repo", type=Path, default=Path(os.environ.get("VIVE_BENCH_REPO", ROOT)))
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/sequence-regions")
    parser.add_argument("--issuer", type=Path, help="use a prepared Core for this source edition")
    parser.add_argument("--jobs", type=int, default=1, help="independent Callgrind clients to run at once")
    parser.add_argument("--out", type=Path, help="retain raw whole/operation profiles and the result")
    args = parser.parse_args()
    if args.first_source:
        if args.edition != "extend-within":
            parser.error("--first-source selects the preceding extend-within edition")
        args.edition = "extend-within-first"
    root = args.products.resolve() if args.products else products(
        args.edition, args.repo.resolve(), args.cache.resolve(), args.issuer)
    with tempfile.TemporaryDirectory(prefix="vive-sequence-regions-") as temporary:
        directory = args.out.resolve() if args.out else Path(temporary)
        directory.mkdir(parents=True, exist_ok=True)
        selected = list(jobs(args.edition, root, args.all))
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            rows = list(pool.map(lambda item: observe(item, directory), enumerate(selected)))
        report = {"edition": args.edition, "source": SOURCES[args.edition], "all_inputs": args.all,
                  "original_values_observed": 2 * len(rows), "whole_matches": sum(
                      r["whole"] == r["original_whole"] for r in rows),
                  "region_matches": sum(r["region"] == r["original_region"] for r in rows),
                  "matched_inclusive_edges": len(rows), "observations": rows}
        if args.out:
            (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps(report))


if __name__ == "__main__":
    main()
