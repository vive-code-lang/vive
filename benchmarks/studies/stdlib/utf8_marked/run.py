"""Replay the six prepared UTF-8 operation tables with their original Callgrind markers."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import partial
import json
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import DATA, options, output, prepare


def select(tables, cases, full):
    result = []
    for name in tables or DATA["tables"]:
        table = DATA["tables"][name]
        for profile in table["profiles"]:
            if cases and profile["name"] not in cases:
                continue
            if not cases and not full and profile["name"] != table["default"]:
                continue
            for column, archived in zip(table["columns"], profile["archived_ir"], strict=True):
                result.append((name, profile, column, archived))
    if not result:
        raise ValueError("No input matched the requested table and case")
    return result


def instruction_count(path):
    fields = {}
    with path.open() as trace:
        for line in trace:
            if line.startswith(("events:", "totals:")):
                key, values = line.split(":", 1)
                fields[key] = values.split()
    index = fields["events"].index("Ir")
    count = int(fields["totals"][index])
    if not 0 < count < 2**63:
        raise ValueError(f"{path} contains an invalid instruction total of {count}")
    return count


def measure(job, programs, directory, check_only, valgrind):
    table, profile, column, archived = job
    case, actor, arm = profile["name"], column["actor"], column["arm"]
    basename = directory / table / case / f"{actor}-{arm}"
    basename.parent.mkdir(parents=True, exist_ok=True)
    trace = basename.with_suffix(".callgrind")
    if actor == "owned" and arm == "vive" and check_only:
        subprocess.run([programs[actor].with_name("check_owned"), *map(str, profile["args"])], check=True)
    command = [programs[actor], arm, *map(str, profile["args"])]
    if not check_only:
        command = [valgrind, "--tool=callgrind", "--instr-atstart=no",
                   f"--callgrind-out-file={trace}", *command]
    job = subprocess.run(command, capture_output=True, text=True)
    basename.with_suffix(".stdout").write_text(job.stdout)
    basename.with_suffix(".stderr").write_text(job.stderr)
    witness = job.stdout.strip()
    if job.returncode or witness != profile["frame"]:
        raise RuntimeError(f"{table}/{case}/{actor}-{arm} exited {job.returncode}, "
                           f"expected {profile['frame']!r}, received {witness!r}\n{job.stderr}")
    return {"table": table, "case": case, "actor": actor, "arm": arm, "args": profile["args"],
            "frame": witness, "archived_ir": archived,
            "ir": None if check_only else instruction_count(trace)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument("--table", action="append", choices=DATA["tables"])
    parser.add_argument("--case", action="append", help="select an exact input name from --list")
    parser.add_argument("--list", action="store_true", help="print table and case names")
    parser.add_argument("--full", action="store_true", help="select every input in each table")
    parser.add_argument("--check-only", action="store_true", help="run original witnesses without Callgrind")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--valgrind", default="valgrind")
    parser.add_argument("--artifacts", type=Path, help="keep individual counters, stdout and stderr")
    parser.add_argument("--output", type=Path, help="write all arm results as JSON")
    args = parser.parse_args()
    if args.list:
        for name in args.table or DATA["tables"]:
            for profile in DATA["tables"][name]["profiles"]:
                print(name, profile["name"])
        return

    jobs = select(args.table, args.case, args.full)
    start = time.monotonic()
    programs = prepare(args, {column["actor"] for _, _, column, _ in jobs})
    prepared = time.monotonic()
    with tempfile.TemporaryDirectory() as temporary:
        directory = args.artifacts or Path(temporary)
        runner = partial(measure, programs=programs, directory=directory, check_only=args.check_only,
                         valgrind=args.valgrind)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            rows = list(pool.map(runner, jobs))
    elapsed = time.monotonic() - prepared
    for row in rows:
        counts = "" if args.check_only else f"  {row['ir']:,} Ir  (archived {row['archived_ir']:,})"
        print(f"{row['table']}/{row['case']}  {row['actor']} {row['arm']}{counts}")
    count = len({(r["table"], r["case"]) for r in rows})
    print(f"Verified {count} inputs across {len(rows)} observations in {elapsed:.2f} s.")
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        report = {"metric": "Callgrind guest Ir inside the original operation markers",
                  "inputs": count, "observations": len(rows), "prepare_seconds": prepared - start,
                  "run_seconds": elapsed, "check_only": args.check_only, "jobs": args.jobs,
                  "machine": platform.machine(),
                  "valgrind": None if args.check_only else output([args.valgrind, "--version"]).strip(),
                  "builds": {name: json.loads(exe.with_name("build.json").read_text())
                             for name, exe in programs.items()}, "rows": rows}
        args.output.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
