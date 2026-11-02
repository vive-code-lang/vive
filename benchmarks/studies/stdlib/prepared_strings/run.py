"""Measure searches, splits, edge comparisons and UTF-8 scans on prepared text."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import partial
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from benchmarks.studies.stdlib.prepared_strings.prepare import DATA, options, products
from benchmarks.studies.stdlib.text_program import direct_programs, instruction_count


def select(args):
    chosen = range(len(DATA["stages"])) if args.all_stages or args.stage else DATA["selected"]
    family = args.family
    case = args.case
    if not args.all and not args.stage and not case and not family:
        family, case = DATA["default"]["family"], DATA["default"]["case"]
    jobs = []
    for index in chosen:
        stage = DATA["stages"][index]
        if family and family != stage["family"]:
            continue
        if args.stage and args.stage != stage["directory"]:
            continue
        selected = [row for row in stage["cases"] if (not case or case == row[0]) and
                    (not args.arm or args.arm == row[1])]
        if not args.all and not case and selected:
            selected = [row for row in selected if row[0] == selected[0][0]]
        jobs.extend((index, row) for row in selected)
    if not jobs:
        raise ValueError("No historical operation matched the selection")
    return jobs


def placement_links(root, args, programs, jobs):
    calls = {}
    for index, row in jobs:
        stage = DATA["stages"][index]
        size = row[3]
        program = (args.original_programs / stage["package"] / stage["directory"] / "run"
                   if args.original_programs else programs[stage["actor"]])
        calls[index, size] = program, size
    return direct_programs(root, calls)


def measure(args, locations, directory, item):
    index, row = item
    stage = DATA["stages"][index]
    case, arm, argv, name_bytes, frame, original, filename = row
    original_dir = (args.original_traces or args.original_programs or Path()) / stage["package"] / stage["directory"]
    observed, witness = None, None
    if args.original_traces:
        observed = instruction_count(original_dir / filename)
        if observed != original:
            raise ValueError(f"Original trace changed for {stage['directory']}/{filename}")
    else:
        output = directory / str(index) / (case + "-" + arm)
        output.parent.mkdir(parents=True, exist_ok=True)
        command = [locations[index, name_bytes], arm, *argv]
        trace = output.with_suffix(".callgrind")
        if not args.check_only:
            command = [args.valgrind, "--tool=callgrind", "--instr-atstart=no",
                       "--callgrind-out-file=" + str(trace), *command]
        result = subprocess.run(command, capture_output=True, text=True)
        output.with_suffix(".stdout").write_text(result.stdout)
        output.with_suffix(".stderr").write_text(result.stderr)
        witness = result.stdout.strip()
        if result.returncode or witness != frame:
            raise RuntimeError(f"{stage['directory']}/{case}/{arm} exited {result.returncode}; "
                               f"expected {frame!r}, received {witness!r}\n{result.stderr}")
        if not args.check_only:
            observed = instruction_count(trace)
    return {"stage": stage["directory"], "family": stage["family"], "actor": stage["actor"],
            "case": case, "arm": arm, "argv": argv, "argv0_bytes": name_bytes, "expected_frame": frame,
            "observed_frame": witness, "original_Ir": original, "observed_Ir": observed}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument("--family", choices=("literal", "matches", "splits", "edges", "raw"))
    parser.add_argument("--stage", help="one original producer directory shown by --list")
    parser.add_argument("--case", help="one original input name shown by --list")
    parser.add_argument("--arm", choices=("vive", "cpp", "rust", "previous"))
    parser.add_argument("--all", action="store_true", help="run every selected input")
    parser.add_argument("--all-stages", action="store_true", help="include all original implementation trials")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--original-traces", type=Path, help="regrade an expanded original packet collection")
    mode.add_argument("--original-programs", type=Path, help="run the actual retained marked executables")
    parser.add_argument("--check-only", action="store_true", help="check the complete original result witnesses")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--valgrind", default="valgrind")
    parser.add_argument("--out", type=Path, help="keep raw profiles, complete outputs and the JSON report")
    args = parser.parse_args()
    if args.list:
        for stage in DATA["stages"]:
            print(stage["family"], stage["directory"], *dict.fromkeys(row[0] for row in stage["cases"]))
        return
    start = time.monotonic()
    jobs = select(args)
    names = sorted({DATA["stages"][i]["actor"] for i, _ in jobs})
    programs = {} if args.original_traces or args.original_programs else products(args, names)
    with (tempfile.TemporaryDirectory(prefix="vive-prepared-strings-") as scratch,
          tempfile.TemporaryDirectory(prefix="vtxt-", dir="/tmp") as links):
        locations = {} if args.original_traces else placement_links(Path(links), args, programs, jobs)
        directory = args.out.resolve() if args.out else Path(scratch)
        directory.mkdir(parents=True, exist_ok=True)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            rows = list(pool.map(partial(measure, args, locations, directory), jobs))
        counts = [r for r in rows if r["observed_Ir"] is not None]
        result = {"profiles": len(rows), "complete_outputs": sum(r["observed_frame"] is not None for r in rows),
                  "instruction_counts": len(counts),
                  "exact_original_Ir": sum(r["observed_Ir"] == r["original_Ir"] for r in counts),
                  "seconds": time.monotonic() - start, "results": rows}
        if args.out:
            (directory / "report.json").write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps(result if len(rows) <= 9 else {k: v for k, v in result.items() if k != "results"}, indent=2))


if __name__ == "__main__":
    main()
