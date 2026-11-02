"""Compare frozen Core, Clang++ and Rust inside each original heap or list measurement."""
import argparse
from collections import deque
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path[:0] = [str(HERE), str(ROOT)]
from benchmarks.measure import orders, summarize
from benchmarks.studies.stdlib.child_clock import busy
from benchmarks.studies.stdlib.source_marks import observe, rust_188
from frozen_products import PINS, products
from run import ORIGINAL, shape

ROLES = ("before", "after", "cpp", "rust")
MASK = (1 << 64) - 1


def wire(cases):
    return "".join(" ".join(map(str, case)) + "\n" for case in cases).encode()


def checked_output(command, arguments, path):
    output = subprocess.check_output(command, input=arguments)
    path.write_bytes(output)
    return output.decode().splitlines()


def list_history(n, mode, holes):
    items = deque()
    for i in range(n):
        (items.appendleft if i & mode else items.append)(i)
    half = n // 2 if holes else 0
    removed = [(items.pop if i & 1 else items.popleft)() for i in range(half)]
    for i in range(n, n + half):
        (items.appendleft if i & mode else items.append)(i)
    return removed, list(items)


def ownership(family, cases, programs, out):
    out.mkdir(parents=True, exist_ok=True)
    tape = wire([case[1] for case in cases])
    rows = []
    prefixes = []
    if family == "heap":
        for name, (n, plan, fork, rank), _ in cases:
            prefixes.extend((n, plan, fork, i) for i in range(rank + 1))
        prefix_tape = wire(prefixes)
        oracle = checked_output([programs["rust"] / "oracle"], prefix_tape, out / "pointer-oracle.stdout")
    for role, product in programs.items():
        if family == "heap":
            actual = checked_output([product / "client"], prefix_tape, out / (role + "-prefixes.stdout"))
            if actual != oracle:
                raise ValueError(f"{role}: heap cursor results disagree with the independent pointer oracle")
        output = checked_output([product / "owners"], tape, out / (role + "-owners.stdout"))
        for (name, inputs, digest), line in zip(cases, output, strict=True):
            ledger, value = line.split("\t")
            columns = ledger.split()
            first, last, allocations, frees, marked_allocs, marked_frees = map(int, columns[:6])
            releases = [tuple(map(int, s.split(","))) for s in columns[6:]]
            identities = {attempt for attempt, _ in releases}
            tags = [tag for _, tag in releases]
            if value != digest or allocations != frees or len(identities) != len(tags):
                raise ValueError(f"{role}/{name}: wrong output, leaked storage, or repeated original owner")
            if family == "heap":
                expected = [(i * 37 + 19) & 255 for i in range(inputs[0])]
                valid = first == 0 and last == len(tags) and sorted(tags) == sorted(expected)
            else:
                removed, remaining = list_history(*inputs)
                valid = (tags[:first] == removed and tags[first:last] == remaining and last == len(tags))
            if not valid:
                raise ValueError(f"{role}/{name}: owner-release ledger disagrees with the original input history")
            rows.append({"role": role, "case": name, "output": value, "allocations": allocations, "frees": frees,
                         "marked_allocations": marked_allocs, "marked_frees": marked_frees,
                         "marked_release_range": [first, last], "original_allocation_and_tag": releases})
    return {"heap_cursor_prefixes_per_role": len(prefixes), "rows": rows}


def marked(args, cases, programs, out):
    def one(job):
        role, (name, inputs, expected) = job
        if args.family == "heap":
            argv = [programs[role] / "mark", *map(str, inputs)]
        else:
            stock = role == "rust"
            argv = [programs["after" if stock else role] / "mark", "rust" if stock else "vive", *map(str, inputs)]
        frame, count = observe(argv, None, out, name + "-" + role)
        if frame != (expected + "\n").encode():
            raise ValueError(f"{role}/{name}: marked call returned the wrong frame")
        return {"case": name, "inputs": inputs, "role": role, "result": expected, "Ir": count}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        return list(pool.map(one, [(role, case) for case in cases for role in programs]))


def clock(args, cases, programs, out):
    out.mkdir(parents=True, exist_ok=True)
    rng = random.Random(args.seed)
    cases = list(cases)
    rng.shuffle(cases)
    rows = []
    for name, inputs, expected in cases:
        calls = args.calls or max(8, 8192 // max(1, inputs[0]))
        blocks = []
        for block, order in enumerate(orders(ROLES, args.blocks, rng)):
            ns = {}
            start = busy(args.sibling)
            for role in order:
                result = subprocess.check_output([programs[role] / "client", *map(str, inputs), str(calls)])
                (out / f"{name}-{block}-{role}.stdout").write_bytes(result)
                value, ns[role] = map(int, result.split())
                if value != (calls * int(expected) & MASK) or ns[role] <= 0:
                    raise ValueError(f"{role}/{name}: wrong clock result {result!r}")
            ticks = busy(args.sibling) - start if start is not None else None
            blocks.append({"order": order, "ns": ns, "sibling_ticks": ticks})
        quiet = [b for b in blocks if not b["sibling_ticks"]]
        rows.append({"case": name, "inputs": inputs, "calls": calls, "quiet_blocks": len(quiet), "blocks": blocks,
                     **summarize(quiet, ROLES, calls, 1)})
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=("heap", "list"))
    parser.add_argument("--repo", type=Path, default=Path(os.environ.get("VIVE_BENCH_CHECKOUT", ROOT)))
    parser.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / "vive-heap-list-frozen")
    parser.add_argument("--issuer", action="append", default=[], metavar="ROLE=CORE")
    parser.add_argument("--lake", default=os.environ.get("LAKE"))
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC"))
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--case", help="select one original input, such as empty or 255-1-1")
    control = parser.add_mutually_exclusive_group()
    control.add_argument("--guard-empty-release", dest="control", action="store_const", const="guarded",
                         help="heap control: skip free(NULL) in the post-unification buffer destructor")
    control.add_argument("--empty-heap-return", dest="control", action="store_const", const="empty",
                         help="heap control: return the empty frame before constructing the iterator")
    parser.add_argument("--events", choices=("instructions", "elapsed", "owners"), default="instructions")
    parser.add_argument("--seed", type=int, default=20261102)
    parser.add_argument("--blocks", type=int, default=8)
    parser.add_argument("--calls", type=int, help="operations per timed child, scaled by input size when omitted")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--sibling", type=int, help="drop paired blocks with busy SMT sibling ticks")
    args = parser.parse_args()
    if args.control and args.family != "heap":
        parser.error("the empty-input controls require the heap input family")
    args.rustc = rust_188(args.rustc)
    args.cache = args.cache.resolve()
    args.issuers = {k: Path(v).resolve() for k, v in (s.split("=", 1) for s in args.issuer)}
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    output = args.artifacts or args.cache / "results" / args.family / args.events / ("full" if args.full else "quick")
    output.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        built = dict(zip(ROLES, pool.map(lambda r: products(args, args.family, r), ROLES)))
    if args.control:
        built["after"] = products(args, args.family, args.control)
    stage = "heap-original" if args.family == "heap" else "list-selected"
    cases = [shape(args.family, row) for row in ORIGINAL[stage]["rows"]]
    checks = ownership(args.family, cases, built, output / "validation")
    default = "mixed" if args.family == "heap" else "255-1-1"
    case = args.case or ("empty" if args.control else default)
    selected = cases if args.full and not args.case else [c for c in cases if c[0] == case]
    if not selected:
        parser.error(f"no original {args.family} input named {case!r}")
    if args.events == "instructions":
        rows = marked(args, selected, built, output / "raw")
    elif args.events == "elapsed":
        rows = clock(args, selected, built, output / "raw")
    else:
        rows = []
    result = {"family": args.family, "events": args.events, "issuers": PINS, "original_panel": stage,
              "control": args.control, "eager_binding": bool(os.environ.get("LD_BIND_NOW")),
              "ownership": checks, "seed": args.seed, "cpu": args.cpu, "sibling": args.sibling, "rows": rows}
    (output / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    summary = f"{args.family}: {len(checks['rows'])} original ownership checks"
    print(summary if args.events == "owners" else summary + f", {len(rows)} {args.events} rows")


if __name__ == "__main__":
    main()
