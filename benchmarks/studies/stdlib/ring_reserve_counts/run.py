"""Replay whole deque calls and their resident reserve or endpoint-rotation worker."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from functools import lru_cache
import gzip
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare import ROOT, STAGES, prepare, run

TABLES = {"exact": "core/bench/deque-exact/results/instructions.tsv",
          "sparse": "core/bench/sparse-run/results/instructions.tsv"}
CARRY = "ac634168376b017eda8e866065b0c9d6532ca2b5"
SCOPES = {"whole": "vive_reserve", "region": "ring_work"}
OPS = ["spare", "contiguous-one", "wrapped-one", "quarter-head-half",
       "quarter-tail-half", "large-growth", "cycle-ends"]
MASK = (1 << 64) - 1


@lru_cache(maxsize=None)
def digest(n, operation):
    turns = n // 2 + 1 if operation == "cycle-ends" else 0
    value = n
    for i in range(n):
        value = (value * 257 + (i + turns) % n) & MASK
    return value


def owners(directory):
    n, cap, pivot = 8, 8, 4
    cases = [(n, cap, pivot, extra, 0) for extra in (0, 1, MASK)]
    def tape(rows):
        return "".join(" ".join(map(str, row)) + "\n" for row in rows)
    def parsed(line):
        head, ledger = line.split("|")
        ok, result, attempts, *frame = map(int, head.split())
        drops = [tuple(map(int, x.split(":"))) for x in ledger.split()]
        return ok, result, attempts, frame, drops
    rust = run([directory / "refusal/rust"], input=tape(cases)).splitlines()
    lines = run([directory / "refusal/checked"], input=tape((*c, -1) for c in cases)).splitlines()
    normal = []
    for c, line, reference in zip(cases, lines, rust, strict=True):
        ok, result, attempts, frame, drops = parsed(line)
        header, tags = reference.split("|")
        phase, capacity, width, *ids = map(int, header.split())
        if (not ok or result != phase or frame != [capacity, width, *ids]
                or [tag for _, tag in drops] != list(map(int, tags.split()))):
            raise ValueError(("exact reserve owner frame", c, line, reference))
        normal.append(dict(input=c, result=result, attempts=attempts, frame=frame, releases=drops))
    growth = normal[1]
    denied = list(range(growth["attempts"]))
    lines = run([directory / "refusal/checked"], input=tape((*cases[1], i) for i in denied)).splitlines()
    refusals = []
    for i, line in zip(denied, lines, strict=True):
        ok, result, attempts, frame, drops = parsed(line)
        expected = {a: tag for a, tag in growth["releases"] if a < i}
        if len(drops) != len(expected) or dict(drops) != expected:
            raise ValueError(("allocation refusal releases", i, line, expected))
        if i < normal[0]["attempts"]:
            if ok or result != MASK or frame:
                raise ValueError(("refused setup", i, line))
        elif not ok or result != (n << 3 | 3) or frame != normal[0]["frame"]:
            raise ValueError(("refused growth changed the deque", i, line))
        refusals.append(dict(denied=i, ok=ok, result=result, attempts=attempts, frame=frame, releases=drops))
    return dict(normal=normal, denials=refusals)


def key(row):
    return row["payload"], int(row["n"]), row["operation"], row["role"], row["scope"]


def regrade(repo, study, history):
    table = run(["git", "-C", repo, "show", CARRY + ":" + TABLES[study]])
    values = {key(row): row["Ir"] for row in history[study]["profiles"]}
    rows = list(csv.DictReader(io.StringIO(table), delimiter="\t"))
    column = "payload" if study == "exact" else "element"
    for row in rows:
        for scope in SCOPES:
            if values[key(row | {"payload": row[column], "scope": scope})] != int(row[scope]):
                raise ValueError(("source table disagrees with original profile", study, row, scope))
    return dict(table=TABLES[study], revision=CARRY, rows=len(rows), process_marks=len(values))


def measure(args, stage, history, dumps):
    start = time.monotonic()
    directory, meter, source = prepare(args, stage)
    prepared = time.monotonic()
    roles = args.roles or [r for r in meter.roles if stage in TABLES or r != "previous"]
    kinds = args.payloads or (["word", "owner"] if args.full else ["owner"])
    sizes = args.sizes or ([4096, 65536] if args.full else [4096])
    operations = args.operations or (OPS if args.full else ["wrapped-one"])
    cases = [(kind, n, op, role) for kind in kinds for n in sizes for op in operations for role in roles]
    original = {key(row): row["Ir"] for row in history.get(stage, {}).get("profiles", [])}
    ordinary = []
    for kind in kinds:
        for n in [16, *sizes]:
            for op in operations:
                for role in roles:
                    exe = directory / kind / role / "ordinary"
                    value = int(run([exe, str(n), str(OPS.index(op))]))
                    if value != digest(n, op):
                        raise ValueError(("complete ring contents", kind, n, op, role, value))
                    ordinary.append(dict(payload=kind, n=n, operation=op, role=role, digest=value))
    ledger = owners(directory)
    checked = time.monotonic()
    def lane(index):
        records = []
        for case_index in range(index, len(cases), len(args.cpus)):
            kind, n, op, role = cases[case_index]
            edge = None
            for scope in SCOPES:
                if scope not in args.scopes:
                    continue
                dump = dumps / f"{stage}-{kind}-{n}-{op}-{role}-{scope}.callgrind"
                exe = directory / kind / role / "ordinary"
                stdout = run(["taskset", "-c", str(args.cpus[index]), args.valgrind, "--tool=callgrind",
                              "--quiet", "--collect-atstart=no", "--toggle-collect=" + SCOPES[scope],
                              "--callgrind-out-file=" + str(dump), exe, str(n), str(OPS.index(op))])
                if int(stdout) != digest(n, op):
                    raise ValueError(("marked ring contents", kind, n, op, role, scope, stdout))
                pid, total, edges = meter.read(dump, ["ring_work"] if scope == "whole" else [])
                if scope == "whole":
                    edge = edges["ring_work"]
                elif edge is not None and edge != total:
                    raise ValueError(("inclusive ring_work", kind, n, op, role, edge, total))
                row = dict(payload=kind, n=n, operation=op, role=role, scope=scope, pid=pid, Ir=total,
                           digest=int(stdout), inclusive_ring_work=edge if scope == "whole" else total)
                if stage in TABLES:
                    row["original_Ir"] = original[key(row)]
                records.append((case_index, row))
        return records
    with ThreadPoolExecutor(max_workers=len(args.cpus)) as pool:
        lanes = list(pool.map(lane, range(len(args.cpus))))
    profiles = [row for _, row in sorted((r for rows in lanes for r in rows), key=lambda r: r[0])]
    return dict(stage=stage, source=source, ordinary=ordinary, owners=ledger, profiles=profiles,
                original_count_matches=sum(r["Ir"] == r.get("original_Ir") for r in profiles)
                if stage in TABLES else None, setup_seconds=prepared-start, correctness_seconds=checked-prepared,
                callgrind_seconds=time.monotonic()-checked)


def main():
    start = time.monotonic()
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("study", choices=TABLES)
    p.add_argument("--repo", type=Path, default=Path(os.environ.get("VIVE_BENCH_HISTORY_DIR", ROOT)))
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/ring-reserve-counts")
    p.add_argument("--cc", default=os.environ.get("CC", "/usr/bin/clang-18"))
    p.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    p.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    for stage in STAGES:
        p.add_argument("--" + stage + "-core", type=Path)
    p.add_argument("--shipping", action="store_true", help="compare the same current ring sources under b5 and c601")
    p.add_argument("--full", action="store_true")
    p.add_argument("--regrade", action="store_true")
    p.add_argument("--payloads", nargs="+", choices=["word", "owner"])
    p.add_argument("--sizes", nargs="+", type=int, choices=[4096, 65536])
    p.add_argument("--operations", nargs="+", choices=OPS)
    p.add_argument("--roles", nargs="+", choices=["checked", "geometric", "previous", "rust"])
    p.add_argument("--scopes", nargs="+", choices=SCOPES, default=list(SCOPES))
    p.add_argument("--cpus", help="comma-separated Linux CPU IDs for independent marked processes")
    p.add_argument("--valgrind", default="valgrind")
    p.add_argument("--profiles-dir", type=Path)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    if args.shipping and args.roles and "previous" in args.roles:
        p.error("the previous provider is defined by the selected historical experiment")
    args.cache = args.cache.resolve()
    if "/" in str(args.lake):
        os.environ["PATH"] = str(Path(args.lake).resolve().parent) + os.pathsep + os.environ["PATH"]
    os.environ["LD_BIND_NOW"] = "1"
    with gzip.open(HERE / "history.json.gz", "rt") as file:
        history = json.load(file)
    result = {"study": args.study, "original": regrade(args.repo, args.study, history)}
    if not args.regrade:
        args.cpus = [int(i) for i in args.cpus.split(",")] if args.cpus else [min(os.sched_getaffinity(0))]
        with tempfile.TemporaryDirectory() as temp:
            dumps = args.profiles_dir or Path(temp)
            dumps.mkdir(parents=True, exist_ok=True)
            result["observations"] = [measure(args, s, history, dumps)
                                      for s in (["before", "after"] if args.shipping else [args.study])]
    result["wall_seconds"] = time.monotonic() - start
    data = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(data)
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
