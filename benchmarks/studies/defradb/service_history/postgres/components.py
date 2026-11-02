#!/usr/bin/env python3
"""Replay the HAVING delimiter scan or the real grouped PostgreSQL response encoder."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import random
import re
import statistics
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import COHORTS, HERE
from crossings import CONTROLS

ORIGINAL = json.loads((HERE / "component_history.json").read_text())
SPLIT_NAMES = ("short", "nested-miss", "nested-hit", "flat-hit", "flat-miss", "nested-spaces")
ENCODER_CASES = ("simple", "and", "or", "nested", "none", "long")


def splitter_grade(products, roles, targets, count):
    functions = {}
    for role in roles:
        for target in targets:
            fn = ctypes.CDLL(str(products / role / target / "impl.so")).separator
            fn.restype = ctypes.c_size_t
            fn.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t]
            functions[role, target] = fn
    sizes = [0, 1, 2, 3, 7, 15, 31, 32, 33, 63, 64, 65, 97, 127, 257, 1024, 4096]
    delimiters = [" AND ", " OR ", "X", "λ", "::", "", ")", "(", "β🌿", "\0", ":"]
    rng = random.Random(638211)
    hits = 0
    for i in range(count):
        n, delimiter = rng.choice(sizes), rng.choice(delimiters)
        if i % 4 == 0:
            value = "".join(rng.choices(["(", "(", ")", ")", "X", " OR ", " AND ", "λ", "🌿", "\0", " "], k=n // 3))
        elif i % 4 == 1:
            value = "a" * n + delimiter + "z"
        elif i % 4 == 2:
            value = "(" + "x" * n + delimiter + "y)" + delimiter + "z"
        else:
            value = (")" if i % 6 else "(") + "b" * n + rng.choice(delimiters)
        raw, mark = value.encode(), delimiter.encode()
        depth, wanted = 0, len(raw)
        for j, byte in enumerate(raw):
            if byte == 40:
                depth += 1
            elif byte == 41:
                depth -= 1
            elif depth == 0 and raw.startswith(mark, j):
                wanted = j
                break
        for key, fn in functions.items():
            got = fn(raw, len(raw), mark, len(mark))
            if got != wanted:
                raise ValueError(f"splitter {key}, corpus case {i}: offset {got}, expected {wanted}")
        hits += wanted < len(raw)
    return {"cases": count, "split": hits, "miss": count - hits}


def encoder_grade(products, roles, work):
    expected = json.loads((HERE / "encoder_rows.json").read_text())
    for role in roles:
        path = work / (role + ".json")
        subprocess.run([products / role / "encoder", "selected_pg_rows"], check=True,
                       env=dict(os.environ, VIVE_PG_OUTPUT=str(path)), stdout=subprocess.DEVNULL)
        if json.loads(path.read_text()) != expected:
            raise ValueError(f"{role} grouped response differs from the original complete PG rows")
    return {"cases": len(expected), "input_documents": 8, "rows": sum(len(groups) for groups, _ in expected.values())}


def run(args, work):
    split = args.component == "splitter"
    roles = args.arm or list(COHORTS[args.cohort]) + (["cpp"] if split and args.cohort != "historical" else [])
    products = (args.products or Path(os.environ.get("VIVE_POSTGRES_HAVING_COMPONENTS",
                ".research-cache/benchmarks/defradb-services/postgres")) / args.component).resolve()
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    targets = args.target or (["generic", "native"] if args.original and split else ["native"])
    if split:
        sizes = ORIGINAL["splitter"]["offsets"]
        cases = args.case or (list(sizes) if args.original else ["short/0", "nested-miss/4096", "nested-hit/4096"])
        for name in cases:
            if name not in sizes:
                raise ValueError(f"unknown splitter case {name}; choose from {', '.join(sizes)}")
        grades = splitter_grade(products, roles, targets, 28000 if args.original else 512)
    else:
        if "cpp" in roles or args.target:
            raise ValueError("the grouped-response encoder uses the upstream Rust application")
        cases = args.case or (list(ENCODER_CASES) if args.original else ["and", "long"])
        if set(cases) - set(ENCODER_CASES):
            raise ValueError(f"encoder cases are {', '.join(ENCODER_CASES)}")
        grades = encoder_grade(products, roles, work)

    rows = []
    rng = random.Random(args.seed)
    blocks = args.rounds or (ORIGINAL[args.component]["blocks"] if args.original else 3)
    if not args.check_only:
        for block in range(blocks):
            order = list(cases)
            rng.shuffle(order)
            for case in order:
                arms = [(role, target) for role in roles for target in (targets if split else [None])]
                rng.shuffle(arms)
                for role, target in arms:
                    if split:
                        kind, size = case.split("/")
                        calls = args.calls or ((600 if int(size) >= 1024 else 2800) if args.original else 256)
                        command = [products / role / target / "bench", str(SPLIT_NAMES.index(kind)), size, str(calls)]
                        elapsed, measured, result = map(int, subprocess.check_output(command, text=True).split())
                        expected = sizes[case] * calls
                        shape = target + "/" + case
                    else:
                        calls = args.calls or ((20 if case == "long" else 120) if args.original else 4)
                        command = [products / role / "encoder", "--ignored", "--nocapture", "timed_pg_rows"]
                        text = subprocess.check_output(command, text=True,
                            env=dict(os.environ, VIVE_PG_CASE=case, VIVE_PG_REPS=str(calls)))
                        elapsed, measured, result = map(int, re.search(r"VIVE_PG (\d+) (\d+) (\d+)", text).groups())
                        expected = ORIGINAL["encoder"]["bytes_per_response"][case] * calls
                        shape = case
                    if (measured, result) != (calls, expected):
                        raise ValueError(f"{role} {shape} returned {(measured, result)}, expected {(calls, expected)}")
                    rows.append({"block": block, "workload": shape, "arm": role, "elapsed_ns": elapsed,
                                 "calls": calls, "result": result})
    summary = {}
    for shape in sorted({row["workload"] for row in rows}):
        times = {role: {row["block"]: row["elapsed_ns"] / row["calls"] for row in rows
                        if (row["workload"], row["arm"]) == (shape, role)} for role in roles}
        first = times[roles[0]]
        summary[shape] = {"median_ns_per_call": {role: statistics.median(values.values()) for role, values in times.items()},
                          "paired_ratio_to_first_arm": {role: statistics.median(v / first[k] for k, v in values.items())
                                                       for role, values in times.items()}}
    return {"component": args.component, "cpu": cpu, "seed": args.seed, "arms": roles, "grades": grades,
            "boundary": ORIGINAL[args.component]["boundary"], "rows": rows, "summary": summary}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("component", choices=("splitter", "encoder"))
    p.add_argument("--products", type=Path, help="the prepared splitter or encoder directory")
    p.add_argument("--cohort", choices=COHORTS, default="frozen")
    p.add_argument("--arm", choices=(*COHORTS["all"], "cpp", *CONTROLS), action="append")
    p.add_argument("--target", choices=("generic", "native"), action="append")
    p.add_argument("--case", action="append", help="e.g. nested-hit/4096 for the splitter or long for the encoder")
    p.add_argument("--rounds", type=int)
    p.add_argument("--calls", type=int)
    p.add_argument("--seed", type=int, default=6322)
    p.add_argument("--cpu", type=int)
    p.add_argument("--check-only", action="store_true")
    p.add_argument("--original", action="store_true")
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    if (args.rounds is not None and args.rounds < 1) or (args.calls is not None and args.calls < 1):
        p.error("rounds and calls must be positive")
    with tempfile.TemporaryDirectory(prefix="vive-pg-components-") as temp:
        text = json.dumps(run(args, Path(temp)), indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
