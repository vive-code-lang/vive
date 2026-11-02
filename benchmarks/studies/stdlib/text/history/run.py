"""Count the original marked ASCII, UTF-16, Unicode, indexed edit and range edit operations."""
import argparse
import base64
from concurrent.futures import ThreadPoolExecutor
from functools import partial
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path[:0] = [str(ROOT), str(ROOT / "core/bench/owned-vector")]
from benchmarks.studies.stdlib.text.history.prepare import DATA, options, products
from benchmarks.studies.stdlib.text_program import direct_programs, instruction_count
from scoped_ir import read as read_edges


def select(args):
    stages = range(len(DATA["stages"])) if args.stage or args.all_stages else DATA["selected"]
    family = args.family
    case = args.case
    if not args.all and not args.all_stages and not args.stage and not family and not case:
        family, case = DATA["default"]["family"], DATA["default"]["case"]
    jobs = []
    for index in stages:
        stage = DATA["stages"][index]
        if (args.stage and stage["directory"] != args.stage) or (family and family != stage["family"]):
            continue
        selected = [c for c in stage["cases"] if (not args.arm or args.arm == c["role"]) and
                    (not args.scope or args.scope == c["scope"]) and (not case or case == c["name"])]
        if not args.all and not case and selected:
            selected = [c for c in selected if c["name"] == selected[0]["name"]]
        jobs.extend((index, c) for c in selected)
    if not jobs:
        raise ValueError("No original text operation matched the selection")
    return jobs


def program_links(args, root, programs, jobs):
    calls = {}
    for index, case in jobs:
        stage = DATA["stages"][index]
        role, size = case["program"], case["argv0_bytes"]
        program = (args.original_programs / stage["package"] / stage["directory"] / role
                   if args.original_programs else programs[index][role])
        calls[index, role, size] = program, size
    return direct_programs(root, calls)


def measure(args, links, frames, directory, job):
    index, case = job
    stage = DATA["stages"][index]
    target = directory / str(index) / Path(case["trace"]).stem
    target.parent.mkdir(parents=True, exist_ok=True)
    trace = target.with_suffix(".callgrind")
    checked = False
    observed = None
    nested = None
    if args.original_traces:
        trace = args.original_traces / stage["package"] / stage["directory"] / case["trace"]
    else:
        command = [links[index, case["program"], case["argv0_bytes"]], *case["full_argv"]]
        if not args.check_only:
            flags = (["--collect-atstart=no", "--toggle-collect=" + case["toggle"]]
                     if case["toggle"] else ["--instr-atstart=no"])
            command = [args.valgrind, "--tool=callgrind", "--quiet", *flags, "--callgrind-out-file=" + str(trace),
                       *command]
        # The standalone cost producers resolve external symbols before entering the measured export.
        env = os.environ | {"LD_BIND_NOW": "1"} if stage["symbol"] else None
        rec = subprocess.run(command, capture_output=True, env=env)
        target.with_suffix(".stdout").write_bytes(rec.stdout)
        target.with_suffix(".stderr").write_bytes(rec.stderr)
        if rec.returncode or rec.stdout != frames[case["frame"]]:
            raise RuntimeError(f"{stage['directory']}/{case['trace']} returned {rec.returncode} "
                               f"and {len(rec.stdout)} bytes, expected {len(frames[case['frame']])} matching bytes")
        checked = True
    if args.original_traces or not args.check_only:
        observed = instruction_count(trace)
        if args.original_traces and observed != case["Ir"]:
            raise ValueError(f"{trace} contains {observed} guest instructions, expected {case['Ir']}")
        if case["scope"] == "whole":
            symbol = case["inner"]
            nested = read_edges(trace, [symbol])[2][symbol]
    return {"stage": index, "case": case["name"], "arm": case["role"], "scope": case["scope"],
            "argv": case["full_argv"], "original_Ir": case["Ir"], "observed_Ir": observed,
            "inner_Ir": nested, "output_checked": checked, "output_bytes": len(frames[case["frame"]])}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    options(p)
    p.add_argument("--family", choices=sorted({s["family"] for s in DATA["stages"]}))
    p.add_argument("--stage", help="select an original source/issuer directory shown by --list")
    p.add_argument("--case")
    p.add_argument("--arm")
    p.add_argument("--scope", choices=("whole", "operation", "prepared"))
    p.add_argument("--list", action="store_true")
    p.add_argument("--all", action="store_true", help="run every input in the selected stages")
    p.add_argument("--all-stages", action="store_true", help="include all historical source treatments")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--original-traces", type=Path, help="regrade the original Callgrind traces")
    mode.add_argument("--original-programs", type=Path, help="measure the retained original programs")
    p.add_argument("--check-only", action="store_true", help="check each complete output without Callgrind")
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--valgrind", default="valgrind")
    p.add_argument("--out", type=Path, help="keep complete outputs, profiles and the measured report")
    args = p.parse_args()
    if args.list:
        for stage in DATA["stages"]:
            print(stage["family"], stage["directory"], *dict.fromkeys(c["name"] for c in stage["cases"]))
        return
    start = time.monotonic()
    jobs = select(args)
    indices = sorted({index for index, _ in jobs})
    built = {} if args.original_programs or args.original_traces else products(args, indices)
    frames = [base64.b64decode(f) for f in DATA["frames"]]
    with (tempfile.TemporaryDirectory(prefix="vive-text-history-") as scratch,
          tempfile.TemporaryDirectory(prefix="vth-", dir="/tmp") as placement):
        out = args.out.resolve() if args.out else Path(scratch)
        links = {} if args.original_traces else program_links(args, Path(placement), built, jobs)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            rows = list(pool.map(partial(measure, args, links, frames, out), jobs))
        operations = {(r["stage"], r["case"], r["arm"]): r["observed_Ir"] for r in rows
                      if r["scope"] == "operation" and r["observed_Ir"] is not None}
        matched = 0
        for row in rows:
            key = row["stage"], row["case"], row["arm"]
            if row["inner_Ir"] is not None and key in operations:
                if row["inner_Ir"] != operations[key]:
                    raise ValueError(f"Whole-call edge {key} disagrees with the independent operation mark")
                matched += 1
        counts = [r for r in rows if r["observed_Ir"] is not None]
        report = {"profiles": len(rows), "complete_outputs": sum(r["output_checked"] for r in rows),
                  "instruction_counts": len(counts), "matched_inner_edges": matched,
                  "exact_original_Ir": sum(r["original_Ir"] == r["observed_Ir"] for r in counts),
                  "seconds": time.monotonic() - start, "results": rows}
        if args.out:
            (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps(report if len(rows) <= 6 else {k: v for k, v in report.items() if k != "results"}, indent=2))


if __name__ == "__main__":
    main()
