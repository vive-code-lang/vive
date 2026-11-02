"""Time complete construction, traversal and destruction of the original word collections."""

from collections import defaultdict
from functools import cache
from pathlib import Path
import argparse
import gzip
import itertools
import json
import math
import os
import random
import shutil
import statistics
import subprocess
import tempfile
import time

from products import FAMILIES, HERE, ROOT, prepare
from profiles import collect

ARMS = {"historical": ("typed", "raw", "rust"),
        "frozen": ("before_typed", "before_raw", "after_typed", "after_raw", "rust", "cpp"),
        "cursor": ("grouped", "scan", "raw", "rust", "cpp")}
CASES = tuple(itertools.product(FAMILIES, (64, 4096, 65536), (0, 1), (0, 1, 16)))
MASK = (1 << 64) - 1


@cache
def history():
    with gzip.open(HERE / "original.json.gz", "rt") as source:
        return json.load(source)


def expected_outputs():
    return {tuple(row["case"]): row["digest"] for row in history()["check"]}


def sibling_ticks(cpu):
    fields = next(line.split()[1:9] for line in Path("/proc/stat").read_text().splitlines()
                  if line.startswith(f"cpu{cpu} "))
    user, nice, system, idle, waiting, irq, softirq, steal = map(int, fields)
    return user + nice + system + irq + softirq + steal, idle + waiting


def observe(products, expected, case, arm, reps, stage, block=None, position=None, sibling=None):
    family, n, mode, passes = case
    program, treatment = products[arm]
    start_ns = time.time_ns()
    first = sibling_ticks(sibling) if sibling is not None else None
    proc = subprocess.Popen([program, family, treatment, str(n), str(mode), str(passes), str(reps)],
                            stdout=subprocess.PIPE, text=True)
    stdout, _ = proc.communicate()
    last = sibling_ticks(sibling) if sibling is not None else None
    stop_ns = time.time_ns()
    if proc.returncode:
        raise RuntimeError(f"{program} {case} {arm} exited with {proc.returncode}")
    ns, digest = map(int, stdout.split())
    wanted = expected[tuple(case)] * reps & MASK
    if digest != wanted:
        raise ValueError(f"{case} {arm} returned {digest}, expected {wanted}")
    row = {"case": case, "arm": arm, "reps": reps, "stage": stage, "block": block,
           "position": position, "pid": proc.pid, "ns": ns, "digest": digest,
           "child_start_ns": start_ns, "child_end_ns": stop_ns}
    if first is not None:
        row["sibling_busy_ticks"] = last[0] - first[0]
        row["sibling_idle_ticks"] = last[1] - first[1]
    return row


def paired(rows, numerator, denominator):
    cells = defaultdict(dict)
    for row in rows:
        if row["stage"] == "full":
            cells[tuple(row["case"])][row["block"], row["arm"]] = row["ns"] / row["reps"]
    output = []
    for case, cell in sorted(cells.items()):
        blocks = sorted({block for block, _ in cell})
        ratios = [cell[block, numerator] / cell[block, denominator] for block in blocks]
        values = sorted(ratios)
        output.append({"case": case, "numerator": numerator, "denominator": denominator,
                       "blocks": len(blocks), "median": statistics.median(values),
                       "q25": values[len(values) // 4], "q75": values[3 * len(values) // 4]})
    return output


def selections(args):
    sizes = args.size or ((64, 4096, 65536) if args.full else (4096,))
    passes = args.passes or ((0, 1, 16) if args.full else (1,))
    layouts = {"deque": ("contiguous", "wrapped"), "map": ("dense", "sparse"), "set": ("dense", "sparse")}
    return [case for case in CASES if case[1] in sizes and case[3] in passes
            and (not args.family or case[0] in args.family)
            and (not args.layout or layouts[case[0]][case[2]] in args.layout)]


def bounded(args, products, expected):
    cases = selections(args)
    arms = ARMS[args.mode]
    rows = [observe(products, expected, case, arm, 1, "check", sibling=args.sibling) for case in cases for arm in arms]
    if args.check_only:
        return rows
    pilots = defaultdict(list)
    for row in rows:
        pilots[tuple(row["case"])].append(row["ns"])
    repeats = {case: args.repetitions or max(1, math.ceil(args.target_ms * 1e6 / statistics.median(times)))
               for case, times in pilots.items()}
    rng = random.Random(args.seed)
    for block in range(args.blocks or len(arms)):
        order = cases.copy()
        rng.shuffle(order)
        for case in order:
            offset = (CASES.index(case) + block) % len(arms)
            for position, arm in enumerate(arms[offset:] + arms[:offset]):
                rows.append(observe(products, expected, case, arm, repeats[case], "full", block, position, args.sibling))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=ARMS)
    parser.add_argument("--history", action="store_true", help="display the retained six-geometry table")
    parser.add_argument("--stage-only", action="store_true")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--instructions", action="store_true", help="profile one complete history per selected arm")
    parser.add_argument("--cache-sim", action="store_true", help="also collect simulated cache and branch events")
    parser.add_argument("--valgrind", default="valgrind")
    parser.add_argument("--jobs", type=int, default=4, help="parallel instruction profiles")
    parser.add_argument("--full", action="store_true", help="all 54 original size/layout/pass cells")
    parser.add_argument("--family", choices=FAMILIES, action="append")
    parser.add_argument("--layout", choices=("contiguous", "wrapped", "dense", "sparse"), action="append")
    parser.add_argument("--size", type=int, choices=(64, 4096, 65536), action="append")
    parser.add_argument("--passes", type=int, choices=(0, 1, 16), action="append")
    parser.add_argument("--schedule", choices=("bounded", "original", "confirmation"), default="bounded",
                        help="original and confirmation replay each retained child in order with its actual repeats")
    parser.add_argument("--library", choices=("original", "integrated"), default="original",
                        help="use the original iterator implementation or the public b5 stdlib with the same callers")
    parser.add_argument("--blocks", type=int)
    parser.add_argument("--repetitions", type=int, help="use the same number of histories in every timed child")
    parser.add_argument("--target-ms", type=float, default=1.0, help="target time for the median arm, using the same repeat count for every arm")
    parser.add_argument("--seed", type=int, default=34173)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--sibling", type=int, help="record the parked Linux sibling’s busy and idle ticks")
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / "vive-shared-iteration")
    parser.add_argument("--work", type=Path)
    parser.add_argument("--cc", default=os.environ.get("CC") or shutil.which("clang-18") or "clang")
    parser.add_argument("--cxx", default=os.environ.get("CXX") or shutil.which("clang++-18") or "clang++")
    parser.add_argument("--gcc", default="gcc-13")
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--lake", default="lake")
    for role in ("historical", "before", "after"):
        parser.add_argument("--" + role + "-core", type=Path)
    args = parser.parse_args()
    if args.mode == "cursor":
        args.library = "integrated"
        args.family = ["map"]
    if args.history:
        retained = history()
        rows = {tuple(r[k] for k in ("family", "n", "mode", "passes")): {**r, "evidence": "original"} for r in retained["ratios"]}
        for r in retained["confirmation_ratios"]:
            rows[tuple(r[k] for k in ("family", "n", "mode", "passes"))] = {**r, "evidence": "confirmation"}
        print(json.dumps([r for c, r in rows.items() if c[1] == 65536 and c[3]], indent=2))
        return
    if args.mode == "historical" and args.library != "original":
        parser.error("the original historical schedule uses the original library")
    if args.schedule != "bounded" and args.mode != "historical":
        parser.error("the retained original schedules use the historical typed, raw and Rust programs")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    args.cache = args.cache.resolve()
    start = time.monotonic()
    source, products = prepare(args)
    if args.stage_only:
        print(source)
        return
    expected = expected_outputs()
    work = (args.work or Path(tempfile.mkdtemp(prefix="vive-shared-iteration-results-"))).resolve()
    work.mkdir(parents=True, exist_ok=True)
    if args.instructions:
        rows = collect(args, work, products, expected, selections(args), ARMS[args.mode])
        report = {"mode": args.mode, "library": source.parent.name, "metric": "complete-history guest instructions", "rows": rows}
        (work / "report.json").write_text(json.dumps(report, indent=2) + "\n")
        print(f"{len(rows)} graded instruction profiles")
        print(work / "report.json")
        return
    if args.schedule == "bounded":
        rows = bounded(args, products, expected)
    else:
        rows = []
        with (work / "children.jsonl").open("w", buffering=1) as journal:
            for record in history()[args.schedule]:
                sample = observe(products, expected, tuple(record["case"]), record["arm"], record["reps"],
                                 record["stage"], record.get("block"), record.get("position"), args.sibling)
                journal.write(json.dumps(sample) + "\n")
                rows.append(sample)
    pairs = {"historical": (("typed", "raw"), ("typed", "rust")),
             "frozen": (("after_typed", "before_typed"), ("after_raw", "before_raw"),
                        ("after_typed", "after_raw"), ("after_typed", "rust"), ("after_typed", "cpp")),
             "cursor": (("grouped", "scan"), ("grouped", "raw"), ("scan", "raw"),
                        ("grouped", "rust"), ("grouped", "cpp"))}[args.mode]
    result = {"mode": args.mode, "library": source.parent.name, "schedule": args.schedule, "cpu": args.cpu, "sibling": args.sibling, "seed": args.seed,
              "elapsed_seconds": time.monotonic() - start, "rows": rows,
              "ratios": [r for a, b in pairs for r in paired(rows, a, b)]}
    (work / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"{len(rows)} checked child observations, {sum(row['reps'] for row in rows)} complete lifecycles in {result['elapsed_seconds']:.2f}s")
    print(work / "report.json")


if __name__ == "__main__":
    main()
