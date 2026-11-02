#!/usr/bin/env python3
"""Measure the original checked sparse-gap callers and their source treatments."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from products import ARMS, CHECKED, KINDS, LAYOUTS, ROOT, digest, prepare
from clocks import regrade, run_clock
from marks import marked


def owner_trace(line):
    ok, value, attempts, *events = line.split()
    return [bool(int(ok)), int(value), int(attempts), [list(map(int, e.split(","))) for e in events]]


def functional(args, policy, history, products):
    frames = history["boundary_frames"]
    stdin = "".join(" ".join(map(str, f["frame"])) + "\n" for f in frames)
    mask_outcomes = history["boundaries"]["matched"]["mutation"]
    masks, checks = [], []
    if args.full and args.check:
        shapes = [(n, stride, cut, width) for n in (1, 64, 4096)
                  for stride in (0, 1, 2, 64, n*2) for cut in sorted({0, n//2, n})
                  for width in sorted({0, 1, n//2})]
        shapes.append((64, 2, 65, 1))
        actors = (*CHECKED, "cpp", "sized", "rust")
    else:
        shapes = [(64, 2, 17, 1), (64, 64, 0, 1), (64, 2, 65, 1)]
        actors = tuple(dict.fromkeys(("base", policy if policy in ARMS else "split", "cpp", "sized", "rust")))
    for stage, root in products.items():
        for arm in (*ARMS, "unmasked"):
            folder = root / arm / "boundaries"
            flavors = ["ordinary"]
            if args.full and (folder / "sanitizer").is_file():
                flavors.append("sanitizer")
            for flavor in flavors:
                result = subprocess.run([folder / flavor], input=stdin, text=True, capture_output=True, check=True)
                traces = [owner_trace(line) for line in result.stdout.splitlines()]
                matches = [r == f["expected"] for r, f in zip(traces, frames, strict=True)]
                expected = matches[:6] == mask_outcomes if arm == "unmasked" else all(matches)
                if result.stderr or not expected:
                    raise ValueError((stage, arm, flavor, matches, result.stderr))
                masks.append(dict(stage=stage, arm=arm, build=flavor, matches=matches, traces=traces))
        for arm in actors:
            for kind in KINDS:
                for layout in LAYOUTS:
                    checks.append((stage, arm, kind, layout, root / arm / (kind + "-" + layout)))
        if args.full and args.check:
            checks.append((stage, "optional", "owners", "driver-first", root / "sized/optional-driver-first"))

    def check(job):
        stage, arm, kind, layout, exe = job
        outcomes = []
        for frame in shapes:
            child = subprocess.run([exe, *map(str, frame), "1"], capture_output=True, text=True)
            n, stride, cut, extra = frame
            if cut > n:
                if child.returncode != 1 or child.stdout or child.stderr:
                    raise ValueError((exe, frame, child.returncode, "refused cut"))
                outcomes.append(None)
            else:
                value = digest(kind, *frame)
                if child.returncode or child.stderr or int(child.stdout.split()[0]) != value:
                    raise ValueError((exe, frame, "complete history"))
                outcomes.append(value)
        return dict(stage=stage, role=arm, kind=kind, layout=layout, outcomes=outcomes)

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        records = list(pool.map(check, checks))
    return dict(frames=shapes, programs=records, owner_frames=[f["frame"] for f in frames], ledgers=masks)


def verify_marks(history):
    rows = history["registered_marks"]
    if len({r["pid"] for r in rows}) != len(rows):
        raise ValueError("Repeated retained profile PID")
    for row in rows:
        if row["inclusive_ir"] <= 0:
            raise ValueError(row["record"])
        kind = "words" if row["symbol"].endswith("words") else "owners"
        if "digest" in row and row["digest"] != digest(kind, *row["frame"][:4]):
            raise ValueError((row["record"], "retained output"))
    counts = {Path(r["record"]).name:r["inclusive_ir"] for r in rows}
    for shape, roles in history["registered_ir"].items():
        for role, kinds in roles.items():
            for kind, ir in kinds.items():
                if counts[f"{shape}-{role}-{kind}.cg"] != ir:
                    raise ValueError((shape, role, kind, "registered field"))
    for shape, roles in history["owning_layout_ir"]["inclusive_Ir"].items():
        for role, ir in roles.items():
            if counts[f"{shape}-{role}.cg"] != ir:
                raise ValueError((shape, role, "extent control"))
    return dict(registered_profiles=len(rows), recorded_output_journals=sum("digest" in r for r in rows),
                primary_split_fields=sum(len(kinds) for roles in history["registered_ir"].values()
                                         for kinds in roles.values()),
                original_sized_fields=sum(len(r) for r in history["owning_layout_ir"]["inclusive_Ir"].values()),
                capacity=history["capacity_ir"], original_cpp_slot_bytes=history["owning_layout_ir"]["sizes"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", choices=("compact", "split", "dispatch", "capacity", "registered"))
    parser.add_argument("--cache", type=Path, default=Path(".cache/vive-bench/sparse-gap-policy"))
    parser.add_argument("--products", type=Path, help="prepared products containing historical/before/after")
    parser.add_argument("--held", type=Path, help="also profile the extracted original sparse-gap program set")
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--cxx", default="clang++-18")
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--sanitizer-cc", help="Clang with matching address/undefined sanitizer runtime")
    for stage in ("historical", "before", "after"):
        parser.add_argument("--"+stage+"-core", type=Path, help="matching Core SDK with nativeC, runtime and std")
    parser.add_argument("--cohorts", nargs="+", choices=("historical", "shipping", "released", "intervention"))
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--jobs", type=int, default=4, help="parallel functional and independent guest counts")
    parser.add_argument("--seed", type=int, default=20261029)
    parser.add_argument("--focus", choices=[f"{label}/{kind}" for label in ("dense-wide", "alternating-narrow", "sparse-narrow", "one-wide") for kind in KINDS], help="one original clock geometry in both linked placements")
    parser.add_argument("--full", action="store_true", help="original 16-cell clock or complete original counter panel")
    parser.add_argument("--check", action="store_true", help="run the complete ownership/output checks without clocks")
    parser.add_argument("--prepare", action="store_true", help="issue and link each selected source")
    parser.add_argument("--regrade", action="store_true", help="regrade the recorded fields without running actors")
    parser.add_argument("--work", type=Path, help="keep raw Callgrind reports here")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    with gzip.open(HERE / "history.json.gz", "rt") as stream:
        history = json.load(stream)
    clock = args.study in ("compact", "split", "dispatch")
    if args.cohorts is None:
        args.cohorts = ("historical", "shipping", "released") if args.study == "split" else ("historical", "shipping")
    if ({"released", "intervention"}.intersection(args.cohorts) or args.focus) and not clock:
        parser.error("released, intervention and --focus select whole-lifecycle clocks")
    original = regrade(args.study, history["clocks"][args.study]) if clock else verify_marks(history)
    result = dict(study=args.study, original=original)
    if not args.regrade:
        if args.cpu is None:
            args.cpu = min(os.sched_getaffinity(0))
        stages = (["historical"] if "historical" in args.cohorts else []) + (
            ["before", "after"] if {"shipping", "released"}.intersection(args.cohorts) else [])
        if "intervention" in args.cohorts and "after" not in stages:
            stages.append("after")
        programs = {stage:prepare(args, stage).resolve() for stage in stages}
        result["products"] = {stage:str(p) for stage,p in programs.items()}
        if not args.prepare:
            result["functional"] = functional(args, args.study, history, programs)
            if not args.check:
                if clock:
                    result["clocks"] = {cohort:run_clock(args, "base" if cohort == "released" else args.study, history["clocks"][args.study],
                                                         programs, cohort) for cohort in args.cohorts}
                else:
                    with tempfile.TemporaryDirectory(prefix="sparse-gap-count-") as work:
                        result["measurements"] = marked(args, args.study, history, programs, args.work or Path(work))
    if args.out:
        args.out.parent.mkdir(exist_ok=True, parents=True)
        opener = gzip.open if args.out.suffix == ".gz" else open
        with opener(args.out, "wt") as f:
            json.dump(result, f, separators=(",", ":"))
            f.write("\n")
    if "clocks" in result:
        print(json.dumps({k:{"cells":len(v["summary"]),"children":len(v["subjects"])} for k,v in result["clocks"].items()}))
    elif "measurements" in result:
        print(json.dumps({"original_fields":result["measurements"]["original_fields"],
                          "measured_profiles":len(result["measurements"]["rows"])}))
    else:
        print(json.dumps({"study":args.study,"original":original,"products":result.get("products",{})}))


if __name__ == "__main__":
    main()
