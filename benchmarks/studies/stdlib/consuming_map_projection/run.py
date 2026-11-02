"""Measure the complete consuming projection on a prebuilt owning map."""
import argparse
from collections import deque
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare import data, options, program

HISTORY = ("isolated", "find", "adjacent", "positive")
DEFAULT = {"isolated": ("tree", "keys", "mixed"), "find": ("hash", "values", "sparse257"),
           "adjacent": ("hash", "keys", "dense65"), "positive": ("tree", "values", "one_then_close"),
           "c78": ("hash", "keys", "dense65")}
MASK = (1 << 64) - 1


def validate_frame(row, frame):
    n, _, prune, directions, limit = map(int, row["argv"])
    side = 1 if row["projection"] == "keys" else 2
    residents = [4 * i + side for i in range(n) if not prune or i % 4 == 0]
    status, count, left, held, *words = map(int, frame.split())
    values = words[::3]
    if (status, count, left, held) != (1, min(limit, len(residents)), len(residents) - len(values),
                                      values[0] if values else MASK):
        raise ValueError(("projection header", row, frame))
    if len(words) != 3 * count or words[1::3] != [v ^ 90 for v in values]:
        raise ValueError(("owning payloads", row, frame))
    if words[2::3] != list(range(len(residents) - 1, left - 1, -1)):
        raise ValueError(("remaining iterator length", row, frame))
    if len(set(values)) != count or not set(values).issubset(residents):
        raise ValueError(("projected residents", row, frame))
    if row["collection"] == "tree":
        ordered = deque(residents)
        expected = [ordered.pop() if directions >> (i % 64) & 1 else ordered.popleft() for i in range(count)]
        if values != expected:
            raise ValueError(("ordered projection", row, frame))


def selected(args):
    originals = data("originals")
    stages = ("c78",) if args.suite == "c78" else HISTORY
    result = []
    for stage in args.stage or stages:
        if stage not in stages:
            raise ValueError(f"{stage} belongs to the other consuming projection study")
        for row in originals["stages"][stage]:
            key = (row["collection"], row["projection"], row["case"])
            if args.case:
                if not any(pattern in "-".join(key) for pattern in args.case):
                    continue
            elif not args.all and key != DEFAULT[stage]:
                continue
            for arm, (count, index) in row["arms"].items():
                frame = originals["frames"][index]
                validate_frame(row, frame)
                result.append((stage, row, arm, count, frame))
    if not result:
        raise ValueError("no original map projections match this selection")
    return result


def measure(args, job, executable, directory):
    stage, row, arm, original, frame = job
    key = "-".join((stage, row["collection"], row["projection"], row["case"], arm))
    argv = [executable, *row["argv"]]
    fresh = None
    if not args.check_only:
        trace = directory / (key + ".callgrind")
        argv = [args.valgrind, "--tool=callgrind", "--instr-atstart=no",
                "--callgrind-out-file=" + str(trace), *argv]
    result = subprocess.run(argv, text=True, capture_output=True, check=True)
    if result.stdout.strip() != frame:
        raise ValueError(f"{key} changed the complete returned frame")
    if not args.check_only:
        fresh = int(re.search(r"^totals:\s*(\d+)", trace.read_text(), re.M)[1])
        collected = int(re.search(r"Collected\s*:\s*([\d,]+)", result.stderr)[1].replace(",", ""))
        if fresh <= 0 or fresh != collected:
            raise ValueError((key, fresh, collected))
    return {"stage": stage, "collection": row["collection"], "projection": row["projection"],
            "case": row["case"], "arm": arm, "argv": row["argv"], "original_ir": original,
            "fresh_ir": fresh, "complete_output": result.stdout.strip()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=("history", "c78"))
    options(parser)
    parser.add_argument("--stage", choices=(*HISTORY, "c78"), action="append")
    parser.add_argument("--case", action="append", help="substring of a collection, projection and fixture name")
    parser.add_argument("--all", action="store_true", help="run all nine fixtures for both projections and collections")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--archived-only", action="store_true", help="check every selected original returned frame")
    parser.add_argument("--check-only", action="store_true", help="run the actual guarded clients without Callgrind")
    parser.add_argument("--valgrind", default="valgrind")
    parser.add_argument("--jobs", type=int, default=1, help="parallel independent instruction marks")
    parser.add_argument("--traces", type=Path, help="retain fresh Callgrind files here")
    parser.add_argument("--output", type=Path, help="save fresh counts, argument vectors and complete returned frames")
    args = parser.parse_args()
    if args.list:
        args.all = True
    jobs = selected(args)
    if args.list or args.archived_only:
        for stage, row, arm, count, _ in jobs:
            print(stage, row["collection"], row["projection"], row["case"], arm, count)
        print(f"{len(jobs)} original marked calls with complete validated frames")
        return
    # Build once before launching children. A Rust program serves the same
    # role at every source checkpoint and each fresh mark has its own trace.
    programs = {}
    for stage, row, arm, _, _ in jobs:
        kind = row["collection"] + "-" + row["projection"]
        if (stage, kind, arm) not in programs:
            programs[stage, kind, arm] = program(args, stage, kind, arm)
    with tempfile.TemporaryDirectory() as temporary:
        directory = args.traces or Path(temporary)
        directory.mkdir(parents=True, exist_ok=True)
        def observe(job):
            stage, row, arm, _, _ = job
            return measure(args, job, programs[stage, row["collection"] + "-" + row["projection"], arm], directory)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            rows = list(pool.map(observe, jobs))
    report = {"suite": args.suite, "compiler": args.compiler, "rows": rows, "output_witnesses": len(rows),
              "fresh_marks": sum(r["fresh_ir"] is not None for r in rows),
              "equal_original_counts": sum(r["fresh_ir"] == r["original_ir"] for r in rows)}
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(rows)} complete frames, {report['fresh_marks']} fresh marks, {report['equal_original_counts']} original counts matched")
    if not args.all:
        for row in rows:
            print(row["stage"], row["collection"], row["projection"], row["case"], row["arm"], row["fresh_ir"])


if __name__ == "__main__":
    main()
