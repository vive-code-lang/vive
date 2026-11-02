"""Replay finite closed worker groups through the original native Lean checkers."""
import argparse
from collections import defaultdict
import csv
import gzip
import json
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import DESIGN, MEASURED, REVISIONS, arguments, issue, stage

DECISION = ("method", "shape", "size", "id", "accepted", "checker_ns")
STATS = ("jobs", "budget", "accepted", "checker_ns", "nodes", "finished", "stranded", "failed", "exhausted")
QUICK_CELLS = {"handoff/2", "race/0", "distinct/0", "chain/2", "pool/1"}
INTEGERS = {"block", "size", "id", "jobs", "budget", "checker_ns", "nodes", "finished", "stranded", "failed", "exhausted", "limit_s"}


def values(row):
    return {key: (int(value) if value else None) if key in INTEGERS else
            {"true": True, "false": False}[value] if key == "accepted" else value for key, value in row.items()}


def parse_output(output, fields):
    return values(dict(zip(fields, output.strip().split("\t"), strict=True)))


def read_tsv(path):
    with path.open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def historical(core):
    design = core / DESIGN
    baseline = read_tsv(design / "baseline.tsv")
    for row in baseline:
        row["size"] = row.pop("spectators")
        row["method"] = "reference"
    series = {"baseline": list(map(values, baseline)),
              "comparison": list(map(values, read_tsv(design / "results/comparison.tsv"))),
              "bounded": list(map(values, read_tsv(design / "results/bounded.tsv")))}
    decisions = {}
    reference = {}
    for name in ("comparison", "baseline"):
        for row in series[name]:
            key = row["shape"], row["size"], row["id"]
            counts_accept = row["finished"] > 0 and row["stranded"] + row["failed"] + row["exhausted"] == 0
            if row["accepted"] != counts_accept or decisions.setdefault(key, row["accepted"]) != row["accepted"]:
                raise ValueError(f"{name} has inconsistent decisions for {key}")
            if row["method"] == "reference":
                counts = tuple(row[field] for field in STATS if field != "checker_ns")
                if reference.setdefault(key, counts) != counts:
                    raise ValueError(f"Reference schedule counts disagree for {key}")
    counts = subprocess.check_output([sys.executable, "-I", "-S", design / "summarize.py",
                                      design / "results/comparison.tsv"], text=True)
    if counts != (design / "results/summary.tsv").read_text():
        raise ValueError("The independent one-token scheduler did not reproduce the recorded summary")
    with gzip.open(design / "results/commands.jsonl.gz", "rt") as stream:
        trials = [command for line in stream if (command := json.loads(line))["label"] == "bounded"]
    for row, command in zip(series["bounded"], trials, strict=True):
        selection = [row["method"], row["shape"], str(row["size"]), str(row["id"])]
        timed_out = row["outcome"] == "timeout"
        if (command["argv"][-4:] != selection or command["timed_out"] != timed_out
                or command["timeout_s"] != row["limit_s"] or timed_out != (row["checker_ns"] is None)):
            raise ValueError(f"Bounded receipt disagrees with the original decision command: {selection}")
        if not timed_out:
            result = parse_output(command["stdout"], DECISION)
            accepted = decisions[row["shape"], row["size"], row["id"]]
            if result["checker_ns"] != row["checker_ns"] or result["accepted"] != accepted:
                raise ValueError(f"Bounded result disagrees with its original clock or schedule: {selection}")
    census = {name: len(rows) for name, rows in series.items()}
    census["completed_checker_ns"] = sum(row["checker_ns"] is not None for rows in series.values() for row in rows)
    census["bounded_timeouts"] = sum(row["outcome"] == "timeout" for row in series["bounded"])
    census["comparable_decisions"] = len(decisions)
    census["independent_schedule_grades"] = len(series["comparison"]) + len(series["baseline"])
    return series, census, decisions


def selected(args, series, row):
    cell = f"{row['shape']}/{row['size']}"
    if args.cell and cell not in args.cell:
        return False
    if args.method and row["method"] != args.method:
        return False
    if args.profile == "bounded":
        return series == "bounded"
    if series == "bounded":
        return args.profile == "original"
    if args.profile == "quick" and not args.cell and cell not in QUICK_CELLS:
        return False
    blocks = args.blocks if args.blocks is not None else (6 if args.profile == "quick" else 12)
    return row["block"] < blocks


def observe(binary, series, row, decisions):
    argv = [str(binary)]
    if series == "bounded":
        argv.append("decision")
    if series != "baseline":
        argv.append(row["method"])
    argv.extend([row["shape"], str(row["size"]), str(row["id"])])
    try:
        process = subprocess.run(argv, check=True, capture_output=True, text=True,
                                 timeout=row.get("limit_s"))
    except subprocess.TimeoutExpired:
        return {"method": row["method"], "shape": row["shape"], "size": row["size"], "id": row["id"],
                "limit_s": row["limit_s"], "outcome": "timeout", "checker_ns": None,
                "original_outcome": row["outcome"], "original_checker_ns": row["checker_ns"]}
    if series == "bounded":
        fields = DECISION
    else:
        fields = (("method",) if series == "comparison" else ()) + ("shape", "size", "id", *STATS)
    observation = parse_output(process.stdout, fields)
    for field in fields:
        if field != "checker_ns" and field in row and row[field] != observation[field]:
            raise ValueError(f"{series} {argv[1:]} changed {field}: {row[field]} → {observation[field]}")
    if series == "bounded":
        key = row["shape"], row["size"], row["id"]
        if observation["accepted"] != decisions[key]:
            raise ValueError(f"The bounded {key} decision disagrees with the accepted schedule")
        observation.update(outcome="completed", original_outcome=row["outcome"], limit_s=row["limit_s"])
    else:
        observation["block"] = row["block"]
    observation.update(method=row["method"], original_checker_ns=row["checker_ns"])
    return observation


def summarize(observations):
    groups = defaultdict(list)
    for row in observations:
        groups[row["series"], row["method"], row["shape"], row["size"]].append(row)
    result = []
    for (series, method, shape, size), group in groups.items():
        fresh = [r["checker_ns"] for r in group if r["checker_ns"] is not None]
        old = [r["original_checker_ns"] for r in group if r["original_checker_ns"] is not None]
        result.append(dict(series=series, method=method, shape=shape, size=size, rows=len(group),
                           completed=len(fresh), median_checker_ns=median(fresh) if fresh else None,
                           original_median_checker_ns=median(old) if old else None))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    arguments(parser)
    parser.add_argument("--profile", choices=("quick", "original", "bounded"), default="quick")
    parser.add_argument("--cell", action="append", metavar="SHAPE/SIZE", help="select a measured geometry (repeatable)")
    parser.add_argument("--method", choices=("reference", "reduced", "cached"))
    parser.add_argument("--blocks", type=int, choices=range(1, 13), metavar="1..12")
    parser.add_argument("--cpu", type=int, help="pin the receiver and its checker children to a Linux CPU")
    parser.add_argument("--history-only", action="store_true", help="regrade the retained rows without issuing a checker")
    parser.add_argument("--prepare-only", action="store_true", help="issue the two original checkers without taking clocks")
    parser.add_argument("--output", type=Path, help="write every observation and its work counts to JSON")
    args = parser.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    comparison_core = stage(args.repo, args.cache, "comparison")
    series, census, decisions = historical(comparison_core)
    report = {"study": "core-design-closed-jobs", "profile": args.profile, "host": platform.platform(),
              "machine": platform.machine(), "cpu": args.cpu, "public_sources": REVISIONS,
              "historical_sources": MEASURED, "historical": census}
    if not args.history_only:
        binaries = {role: issue(args.repo, args.cache, role, args.lean) for role in REVISIONS}
        report["products"] = {role: str(path) for role, path in binaries.items()}
        if not args.prepare_only:
            expected = read_tsv(comparison_core / DESIGN / "results/corpus.tsv")[0]
            counts = subprocess.check_output([binaries["comparison"], "audit"], text=True).split()
            if list(expected.values()) != counts:
                raise ValueError(f"The original finite template corpus changed: {counts}")
            report["corpus"] = {key: int(value) for key, value in expected.items()}
            samples = []
            start = perf_counter_ns()
            for name, rows in series.items():
                program = binaries["baseline" if name == "baseline" else "comparison"]
                for row in rows:
                    if selected(args, name, row):
                        samples.append({"series": name, **observe(program, name, row, decisions)})
            if not samples:
                parser.error("The selection contains no original checker observations")
            report["replay_wall_ns"] = perf_counter_ns() - start
            report["summary"] = summarize(samples)
            report["observations"] = samples
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps({"output": str(args.output), "historical": census, "rows": len(report.get("observations", []))}))
    else:
        print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
