#!/usr/bin/env python3
"""Measure a complete hash-table or deque lifetime using its original client."""
import argparse
import gzip
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from engine import FAMILIES, FROZEN_ARMS, comparisons, digest, grade_rows, original_plan, sample
from observers import heap, instructions
from prepare import RECIPES, programs, sampler, stage_input
from released import programs_for_release

DEFAULT_CACHE = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "vive-bench/container-lifecycle"


def historical(name):
    family = FAMILIES[name]
    records = []
    for item in family["history"]:
        prefix = HERE / "history" / item["name"]
        plan = json.loads(prefix.with_name(prefix.name + "-protocol.json").read_text())
        rows = {}
        for kind in ("samples", "groups"):
            with gzip.open(prefix.with_name(prefix.name + "-" + kind + ".jsonl.gz"), "rt") as stream:
                rows[kind] = [json.loads(line) for line in stream]
        complete = item["status"] == "scored"
        grade = grade_rows(rows["samples"], rows["groups"], plan, digest(family), require_complete=complete)
        blocks = {}
        for group in rows["groups"]:
            if group["accepted"]:
                case = tuple(group["case"])
                blocks[case] = blocks.get(case, 0) + 1
        grade["completed_cells"] = sum(count == len(plan["orders"]) for count in blocks.values())
        grade["scored_groups"] = grade["admitted_groups"] if complete else 0
        grade["status"] = item["status"]
        record = {"name": item["name"], "grade": grade}
        if complete:
            arms = list(plan["modes"])
            pairs = [(arms[-2], arm) for arm in arms if arm != arms[-2]]
            record["cases"] = comparisons(rows["samples"], rows["groups"], pairs)
        records.append(record)
    return {"family": name, "observations": records}


def case_arg(value):
    try:
        kind, size, mode, layout = value.split("/")
        return [kind, int(size), int(mode), layout]
    except ValueError as error:
        raise argparse.ArgumentTypeError("use KIND/SIZE/MODE/LAYOUT") from error


def quiet_cpu():
    available = sorted(os.sched_getaffinity(0))
    def busy():
        lines = Path("/proc/stat").read_text().splitlines()
        return {int(fields[0][3:]): sum(int(fields[i]) for i in (1, 2, 3, 6, 7, 8))
                for line in lines if line.startswith("cpu") and line[3].isdigit()
                for fields in (line.split(),)}
    siblings = {}
    for cpu in available:
        text = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read_text()
        peers = set()
        for segment in text.strip().split(","):
            bounds = [int(i) for i in segment.split("-")]
            peers.update(range(bounds[0], bounds[-1] + 1))
        if len(peers) == 2:
            siblings[cpu] = (peers - {cpu}).pop()
    if not siblings:
        raise SystemExit("This clock requires an x86 Linux SMT pair. Use --history to grade retained records.")
    first = busy()
    time.sleep(0.075)
    last = busy()
    return min(siblings, key=lambda cpu: (last[siblings[cpu]] - first[siblings[cpu]],
                                         last[cpu] - first[cpu], cpu))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=FAMILIES)
    parser.add_argument("--repo", type=Path, default=HERE.parents[3])
    parser.add_argument("--cache", type=Path, default=DEFAULT_CACHE)
    parser.add_argument("--cpu", type=int, help="Linux logical CPU with one idle SMT sibling")
    parser.add_argument("--comparison", choices=("original", "frozen", "release"), default="original")
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--full", action="store_true", help="all recorded input cells at 175 ms per arm")
    scope.add_argument("--case", action="append", type=case_arg, metavar="KIND/SIZE/MODE/LAYOUT",
                       help="select one recorded input cell; repeat to select several")
    parser.add_argument("--list-cases", action="store_true", help="show the original input cells")
    parser.add_argument("--seed", type=int, help="override the original randomized case schedule")
    parser.add_argument("--target-ms", type=int, help="override the per-arm calibration duration")
    observer = parser.add_mutually_exclusive_group()
    observer.add_argument("--heap", action="store_true", help="observe allocation requests and peak live bytes")
    observer.add_argument("--instructions", action="store_true", help="count the complete linked export with Callgrind")
    parser.add_argument("--calls", type=int, default=1, help="lifetimes in each instruction or allocation profile")
    parser.add_argument("--valgrind", default="valgrind")
    parser.add_argument("--history", action="store_true", help="regrade original physical child records")
    parser.add_argument("--stage-only", action="store_true", help="restore the selected historical source inputs")
    parser.add_argument("--prepare-only", action="store_true", help="issue and check clients without timing")
    parser.add_argument("--issuer", action="append", default=[], metavar="ROLE=CORE",
                        help="reuse a compiled historical issuer, before or after Core")
    parser.add_argument("--lake", default=shutil.which("lake") or "lake")
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--artifacts", type=Path, help="retain every calibration, timed child and admitted group")
    args = parser.parse_args()
    if args.calls < 1:
        parser.error("--calls must be positive")
    if args.history:
        print(json.dumps(historical(args.family), indent=2))
        return
    family = FAMILIES[args.family]
    plan = original_plan(family)
    if args.list_cases:
        print("\n".join("/".join(map(str, case)) for case in plan["cases"]))
        return
    if args.case and any(case not in plan["cases"] for case in args.case):
        parser.error("choose a recorded input from --list-cases")
    repo, cache = args.repo.resolve(), args.cache.resolve()
    if args.stage_only:
        if args.comparison != "original":
            role = family.get("frozen_program", family["program"])
            keys = [RECIPES["roles"][role]["program"], "before", "after"]
        else:
            roles = {source for source, _ in family["arms"].values()}
            if args.family == "deque-close":
                roles.add("deque-operator")
            keys = sorted({RECIPES["roles"][role][part] for role in roles for part in ("program", "issuer")})
        print(json.dumps({key: str(stage_input(repo, cache, key)) for key in keys}, indent=2))
        return
    if not sys.platform.startswith("linux"):
        parser.error("the original Clang and Rust clients target x86-64-v3 Linux; use --history to grade their records here")
    overrides = {k: Path(v) for k, v in (option.split("=", 1) for option in args.issuer)}
    frozen = args.comparison != "original"
    cases = args.case or (plan["cases"] if args.full else family["quick"])
    kinds = sorted({case[0] for case in cases})
    arms = FROZEN_ARMS if frozen else tuple(family["arms"])
    links = {}
    for kind in kinds:
        for arm in arms:
            if frozen:
                role = family.get("frozen_program", family["program"])
                compiler = "after" if arm == "after" else "before"
                language = "vive" if arm in ("before", "after") else arm
            else:
                role, language = family["arms"][arm]
                compiler = "historical"
            if args.comparison == "release" and language == "vive":
                path = programs_for_release(repo, cache, role, compiler, kind, family, args, overrides)
            else:
                path = programs(repo, cache, role, compiler, kind, args, overrides)
            links[kind, arm] = (path, language)
    if args.prepare_only:
        print(json.dumps({kind + "/" + arm: str(path) for (kind, arm), (path, _) in links.items()}, indent=2))
        return

    def executable(kind, arm, layout):
        path, language = links[kind, arm]
        return path / f"{kind}-{language}-{layout}"

    cpu = args.cpu if args.cpu is not None else quiet_cpu()
    with tempfile.TemporaryDirectory(prefix="vive-container-lifecycle-") as temporary:
        output = args.artifacts.resolve() if args.artifacts else Path(temporary)
        if args.heap:
            result = heap(family, cases, arms, links, repo, output, cpu, args)
            (output / "heap.json").write_text(json.dumps(result, indent=2) + "\n")
        elif args.instructions:
            result = instructions(family, cases, arms, executable, lambda kind, arm: links[kind, arm][1],
                             output, cpu, args.valgrind, args.calls)
            (output / "instructions.json").write_text(json.dumps(result, indent=2) + "\n")
        else:
            result = sample(args.family, sampler(repo, cache), executable, output, cpu, full=args.full,
                            selected=args.case, target_ms=args.target_ms, seed=args.seed, comparison=args.comparison)
        print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
