#!/usr/bin/env python3
"""Attribute the two frozen compilers' instruction counts to measured work and shared function families."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from scoped_audio import ROOT, dump

ALIASED_NAME = re.compile(r"\((\d+)\)(?: (.*))?")


def exclusive_instructions(path):
    """Read Callgrind's compressed names and exclude the cost attributed to a called function."""
    names = {}
    costs = Counter()
    current = ""
    call_cost = False
    positions = 1
    total = None
    with path.open() as profile:
        for record in profile:
            line = record.rstrip("\n")
            if line.startswith("positions:"):
                positions = len(line.split()) - 1
            elif line.startswith(("fn=", "cfn=")):
                name = line.partition("=")[2]
                match = ALIASED_NAME.fullmatch(name)
                if match:
                    index, value = match.groups()
                    if value is not None:
                        names[index] = value
                    name = names[index]
                if line.startswith("fn="):
                    current = name
            elif line.startswith("calls="):
                call_cost = True
            elif line.startswith("totals:"):
                total = int(line.split()[1])
            elif line and line[0] in "+-*0123456789":
                columns = line.split()
                if not call_cost and len(columns) > positions:
                    costs[current] += int(columns[positions])
                call_cost = False
    if sum(costs.values()) != total:
        raise ValueError(f"Exclusive instruction counts do not sum to the profile total in {path.name}")
    return total, costs


def family(function):
    for component in ("WordCircuit", "StoredWord", "Cursor_Domain"):
        if component in function:
            return component
    if function.startswith(("lean_dec", "lean_inc")):
        return "Lean reference counting"
    if function.startswith(("mi_", "lean_alloc", "_int_free", "_int_malloc")):
        return "Allocation"
    return "Other"


def control(role, name, core, out):
    arguments = []
    if name == "one-word":
        source = out / (role + ".vive")
        directive = "import storage\n\n" if role == "before" else ""
        source.write_text(directive + "proc passthrough in value:word out?:word ok = out err =\n  set out value\n  return ok\nend\n")
        arguments = ["export", source, "passthrough", "vive_port_entry"]
    binary = core / ".lake/build/bin/nativeC"
    env = os.environ | {"LEAN_NUM_THREADS": "1", "VIVE_STDLIB": str(core / "std")}
    profile = out / f"{role}-{name}.callgrind"
    command = ["valgrind", "--tool=callgrind", "--quiet", "--callgrind-out-file=" + str(profile), binary, *arguments]
    process = subprocess.run(command, capture_output=True, env=env)
    if name == "usage":
        if process.returncode == 0 or b"usage:" not in process.stderr:
            raise ValueError(f"{role} did not report its normal usage diagnostic")
    else:
        process.check_returncode()
    total, costs = exclusive_instructions(profile)
    return {"ir": total, "output_c_bytes": len(process.stdout), "largest_self_functions": costs.most_common(12)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profiles", type=Path, default=Path(tempfile.gettempdir()) / "vive-selected-issuer",
                        help="result directory of core-select-store-issuer with both frozen compilers")
    parser.add_argument("--before-core", type=Path, required=True)
    parser.add_argument("--after-core", type=Path, default=ROOT / "core")
    parser.add_argument("--full", action="store_true", help="read all prepared application roots and run the four controls serially")
    parser.add_argument("--jobs", type=int, help="override concurrent controls, capped by the available CPUs")
    parser.add_argument("--out", type=Path, default=Path(tempfile.gettempdir()) / "vive-selected-issuer-profile")
    args = parser.parse_args()
    work = args.out.resolve()
    work.mkdir(parents=True, exist_ok=True)
    cores = {"before": args.before_core.resolve(), "after": args.after_core.resolve()}
    result = {"controls": {}, "roots": {}}
    cpus = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count() or 1
    jobs = args.jobs if args.jobs is not None else (1 if args.full else 4)
    with ThreadPoolExecutor(max_workers=min(jobs, cpus, 4)) as pool:
        pending = {(role, name): pool.submit(control, role, name, core, work)
                   for role, core in cores.items() for name in ("usage", "one-word")}
        for (role, name), future in pending.items():
            result["controls"].setdefault(name, {})[role] = future.result()

    rows = json.loads((args.profiles / "result.json").read_text())["rows"]
    available = dict.fromkeys(row["root"] for row in rows)
    roots = sorted(available) if args.full else list(available)[:1]
    for root in roots:
        totals = {}
        grouped = {}
        by_role = {}
        for role in cores:
            totals[role], costs = exclusive_instructions(args.profiles / f"{role}-{root}-0.callgrind")
            families = Counter()
            for function, count in costs.items():
                families[family(function)] += count
            by_role[role] = costs
            grouped[role] = families
        delta = by_role["after"].copy()
        delta.subtract(by_role["before"])
        result["roots"][root] = {
            **totals, "delta": totals["after"] - totals["before"], "families": grouped,
            "added_self": delta.most_common(12), "removed_self": sorted(delta.items(), key=lambda row: row[1])[:12],
            "before_top": by_role["before"].most_common(12), "after_top": by_role["after"].most_common(12),
        }
    dump(work / "result.json", result)
    print(work / "result.json")


if __name__ == "__main__":
    main()
