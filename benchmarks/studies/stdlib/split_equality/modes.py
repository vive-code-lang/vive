"""Reissue the prepared forward, reverse, alternating and bounded resident split marks."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
import os
from pathlib import Path
import platform
import re
import runpy
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from model import BASE, HERE
from products import ROOT, prepare_actors
from benchmarks.studies.stdlib.source_marks import rust_188
from benchmarks.toolchain_sources import archive, issuer_lock

STUDY = "stdlib-slice-split-resident-modes"
ROLE_COLUMNS = {"cursor": "original_Ir", "resident-direct": "direct_Ir", "rust-dynamic": "rust_Ir"}
ORACLE = "core/bench/slice-split/query/measure.py"


def original():
    with gzip.open(HERE / "mode-observations.json.gz", "rt") as f:
        data = json.load(f)
    table = {(r["kind"].removeprefix("split_"), int(r["n"]), int(r["mode"]), r["layout"]): r for r in data["table"]}
    for row in data["rows"]:
        key = row["kind"], row["n"], row["mode"], row["layout"]
        if (row["guest_Ir"] != int(table[key][ROLE_COLUMNS[row["role"]]])
                or row["argv"][1:] != list(map(str, (row["n"], row["mode"], row["repeat"])))):
            raise ValueError(f"retained split mark differs for {row['role']}/{key}")
    return data


def oracle(args):
    tree = args.cache / "mode-oracle"
    with issuer_lock(tree):
        if not (tree / ORACLE).is_file():
            archive(args.repo, BASE, [ORACLE, "core/bench/slice-chunks/traversal/measure.py",
                                      "core/bench/owned-vector/paired_lifecycle.py", "core/bench/algorithms/measure.py",
                                      "core/bench/btree-into/sample_clear.py"], tree)
    return runpy.run_path(str(tree / ORACLE))["expected"]


def select(args, rows):
    if args.full or args.mode or args.kind or args.size or args.layout or args.role:
        return [row for row in rows if (not args.mode or row["mode"] in args.mode)
                and (not args.kind or row["kind"] == args.kind) and (not args.size or row["n"] in args.size)
                and (not args.layout or row["layout"] == args.layout) and (not args.role or row["role"] in args.role)]
    quick = {("word", 4096, 5, "clock-first"), ("owner", 65536, 6, "kernel-first")}
    return [row for row in rows if (row["kind"], row["n"], row["mode"], row["layout"]) in quick]


def retained(root, row):
    kind = "split_" + row["kind"]
    if row["role"] == "resident-direct":
        return root / "xatu-split-direct-original-products" / kind / ("direct-" + row["layout"])
    arm = "vive" if row["role"] == "cursor" else "rust"
    return root / "original" / f"{kind}-{arm}-{row['layout']}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="collect all 168 original marked calls")
    parser.add_argument("--events", choices=("instructions", "regrade"), default="instructions")
    parser.add_argument("--kind", choices=("word", "owner"))
    parser.add_argument("--size", action="append", type=int)
    parser.add_argument("--mode", action="append", type=int, choices=(0, 1, 3, 4, 5, 6, 7))
    parser.add_argument("--layout", choices=("clock-first", "kernel-first"))
    parser.add_argument("--role", action="append", choices=ROLE_COLUMNS)
    parser.add_argument("--retained", type=Path, help="use the extracted original linked products for a separate control")
    parser.add_argument("--repo", type=Path, default=Path(os.environ.get("VIVE_BENCH_CHECKOUT", ROOT)))
    parser.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / "vive-forward-split-equality")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--issuer", type=Path, help="prepared historical Core directory")
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC"))
    parser.add_argument("--lake")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--valgrind", default="valgrind")
    args = parser.parse_args()
    data = original()
    out = (args.artifacts or Path(tempfile.mkdtemp(prefix="vive-split-resident-modes-"))).resolve()
    out.mkdir(parents=True, exist_ok=True)
    report = dict(study=STUDY, sources=data["sources"], original_rows=len(data["rows"]))
    if args.events == "regrade":
        report["regraded"] = len(data["rows"])
        print(f"{STUDY}: {report['regraded']} original marked processes match the three-role table")
    else:
        if platform.system() != "Linux" or platform.machine() != "x86_64":
            parser.error("the original ELF placements and Callgrind marks require x86-64 Linux")
        args.repo, args.cache = args.repo.resolve(), args.cache.resolve()
        args.issuers = {"historical": args.issuer} if args.issuer else {}
        rows = select(args, data["rows"])
        if not rows:
            parser.error("no original marked geometry matches")
        if not args.retained:
            args.rustc = rust_188(args.rustc)
            prepare_actors(args, {(r["role"], r["kind"], r["pattern"]) for r in rows})
        expected = oracle(args)
        raw = out / "callgrind"
        raw.mkdir(exist_ok=True)
        def observe(row):
            role, kind, pattern, n, mode, layout = (row[k] for k in ("role", "kind", "pattern", "n", "mode", "layout"))
            exe = retained(args.retained, row) if args.retained else args.cache / "products" / role / kind / pattern / layout
            file = raw / f"{role}-{kind}-{n}-{mode}-{layout}.out"
            proc = subprocess.run([args.valgrind, "--quiet", "--tool=callgrind", "--collect-atstart=no",
                                   "--toggle-collect=state_query", "--callgrind-out-file=" + str(file),
                                   exe, str(n), str(mode), "1"], text=True, capture_output=True, check=True,
                                  env={**os.environ, "LD_BIND_NOW": "1"})
            witness = int(proc.stdout.split()[0])
            if witness != expected(n, mode):
                raise ValueError(f"{role}/{kind}/{n}/{mode} changed its predicate-call or piece digest")
            profile = file.read_text()
            count = int(re.search(r"^summary:\s*(\d+)", profile, re.MULTILINE)[1])
            if not count:
                raise ValueError(f"{exe} did not enter state_query")
            return dict(role=role, kind=kind, n=n, mode=mode, layout=layout, witness=witness,
                        original_Ir=row["guest_Ir"], fresh_Ir=count, original_pid=row["pid"],
                        pid=int(re.search(r"^pid:\s*(\d+)", profile, re.MULTILINE)[1]), profile=file.name)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            report["observations"] = list(pool.map(observe, rows))
        report["product_source"] = "retained executable" if args.retained else "source reissue"
        report["equal_counts"] = sum(r["original_Ir"] == r["fresh_Ir"] for r in report["observations"])
        print(f"{STUDY}: {len(rows)} complete digests, {report['equal_counts']} exact original state_query counts")
    (out / "result.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
