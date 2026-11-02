#!/usr/bin/env python3
"""Measure the splice operation on prebuilt word vectors at the original Callgrind marks."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare import actor, cpp_actor, data, options, roles


@cache
def digest(n, first, stop, added):
    h = 7
    for words in (range(first + 1, stop + 1), range(n, stop, -1),
                  range(4 * n + added - 1, 4 * n - 1, -1), range(first, 0, -1)):
        for word in words:
            h = (33 * h + word) & 0xffffffffffffffff
    return h


def records(args):
    historical = data("history")
    rows = historical["baseline" if args.stage == "controls" else args.stage]["rows"]
    selected = []
    for row in rows:
        name = f"{row['n']}-{row['shape']}"
        key = tuple(row[k] for k in ("n", "first", "stop", "added"))
        expected = digest(*key)
        if expected != row["digest"]:
            raise ValueError((name, "original removed and surviving words", expected, row["digest"]))
        if args.case and name not in args.case:
            continue
        if not args.case and not (args.all or args.archived_only or args.list) and name not in ("4096-front-one", "65536-grow-middle"):
            continue
        selected.append((name, key, row))
    return selected


def measure(args, directory, job, eager_binding=False):
    name, key, role, treatment, executable, old = job
    argv = [str(executable), treatment, *map(str, key)]
    trace = directory / (name + "-" + role + ".callgrind")
    command = argv if args.check_only else [args.valgrind, "--tool=callgrind", "--instr-atstart=no",
                                            "--callgrind-out-file=" + str(trace), *argv]
    env = {**os.environ, "LD_BIND_NOW": "1"} if eager_binding else None
    child = subprocess.run(command, env=env, capture_output=True, text=True, check=True)
    value = int(child.stdout.strip())
    if value != digest(*key):
        raise ValueError((name, role, value))
    count = None
    if not args.check_only:
        header = trace.read_text()
        if "events: Ir\n" not in header:
            raise ValueError((name, role, "missing instruction counter"))
        count = int(re.search(r"^totals: (\d+)$", header, re.M)[1])
    return {"case": name, "arm": role, "argv": argv, "witness": value, "guest_Ir": count,
            "original_guest_Ir": old}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=(*data("history"), "controls"))
    options(parser)
    parser.add_argument("--case", action="append", help="e.g. 65536-grow-middle")
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--archived-only", action="store_true")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--valgrind", default="valgrind")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--traces", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    selected = records(args)
    if not selected:
        parser.error("no matching prepared splice geometry")
    if args.list:
        print("\n".join(name for name, _, _ in selected))
        return
    if args.archived_only:
        if args.stage == "controls":
            parser.error("the four-arm matched comparison is a fresh control")
        samples = [{"case": name, "arm": arm, "guest_Ir": row[arm], "witness": row["digest"]}
                   for name, _, row in selected for arm in ("vive", "rust")]
    else:
        builds = {role: actor(args, role) for role in roles(args.stage)}
        if args.stage == "controls":
            programs = [(name, "vive", exe) for name, exe in builds.items()]
            programs.extend([("rust", "rust", builds["after"]), ("cpp", "cpp", cpp_actor(args))])
        else:
            programs = [(arm, arm, builds[args.stage]) for arm in ("vive", "rust")]
        jobs = [(name, key, arm, treatment, exe, row[arm] if args.stage != "controls" else None)
                for name, key, row in selected for arm, treatment, exe in programs]
        with tempfile.TemporaryDirectory(prefix="vive-splice-ir-") as tmp:
            directory = args.traces or Path(tmp)
            directory.mkdir(parents=True, exist_ok=True)
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                samples = list(pool.map(lambda job: measure(args, directory, job, args.stage == "controls"), jobs))
    result = {"stage": args.stage, "cases": len(selected), "archived": args.archived_only,
              "check_only": args.check_only, "eager_dynamic_binding": args.stage == "controls", "samples": samples}
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{args.stage}: {len(selected)} geometries, {len(samples)} complete witnesses, "
          f"{sum(r['guest_Ir'] is not None for r in samples)} instruction marks")


if __name__ == "__main__":
    main()
