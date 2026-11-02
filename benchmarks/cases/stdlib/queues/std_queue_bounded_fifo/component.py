"""Replay the pinned bounded Doc queue component or its complete query-server receipts."""
import argparse
from collections import defaultdict, deque
import gzip
import json
from pathlib import Path
import re
import statistics
import subprocess

ROOT = Path(__file__).resolve().parents[5]
REV = "9fce11ce46"
ARMS = ("rust", "cpp", "composed", "window")
WIDTHS = (1, 2, 65, 1025)
MASK = 2**64 - 1


def expected(n, width):
    tail = deque(range(n), maxlen=width)
    earlier = len(tail) >= width
    if earlier:
        tail.popleft()
    h = 7 + int(earlier)
    for i in tail:
        for word in (*f"row-{i:08x}".encode(), i, i ^ 90, i * 33, 4):
            h = (h * 33 + word) & MASK
    return h


def receipt(name, revision=REV):
    return subprocess.check_output(["git", "-C", ROOT, "show", f"{revision}:core/bench/deque-window/results/{name}"])


def component(rows, arms):
    blocks = defaultdict(dict)
    for arm, n, width, block, calls, raw in rows:
        ns, h = map(int, raw.split())
        if h != (calls * expected(n, width)) & MASK:
            raise ValueError(f"bad cloned document digest for {arm}, n={n}, width={width}")
        blocks[n, width, block][arm] = ns / calls
    results = []
    for n, width in sorted({(n, width) for n, width, _ in blocks}):
        group = [arms for (size, limit, _), arms in blocks.items() if (size, limit) == (n, width)]
        results.append(dict(rows=n, width=width, blocks=len(group),
                            ns_per_scan={arm: statistics.median(row[arm] for row in group) for arm in arms},
                            paired_over={arm: statistics.median(row[arms[-1]] / row[arm] for row in group) for arm in arms[:-1]}))
    return results


def saved_component(split):
    data = receipt("split-entry/timing.jsonl.gz", "891a340f1") if split else receipt("timing.jsonl.gz")
    for line in gzip.decompress(data).splitlines():
        row = json.loads(line)
        if row["stage"] == "full":
            if row["status"]:
                raise ValueError(f"saved document queue failed for {row['argv']}")
            yield (row["arm"], row["n"], row["width"], row["block"], row["repeats"], row["stdout"])


def fresh_component(exe, calls, blocks, arms, split_exe):
    for width in WIDTHS:
        for block in range(blocks):
            order = arms[block % 4:] + arms[:block % 4]
            for arm in order:
                native, mode = (split_exe, "window") if arm == "split" else (exe, arm)
                raw = subprocess.check_output([native, mode, "4096", str(width), str(calls)], text=True)
                yield arm, 4096, width, block, calls, raw


def application():
    report = json.loads(receipt("application/summary.json"))
    if report["state"] != "complete" or report["errors"]:
        raise ValueError("saved server cohort is incomplete")
    results = []
    for name, case in report["cases"].items():
        rows = case["block_medians_ns"]
        results.append(dict(case=name, blocks=len(rows),
                            window_over={arm: statistics.median(row["window"] / row[arm] for row in rows)
                                         for arm in ("rust", "raw", "typed")}))
    sizes = re.findall(r"([\d,]+)(?: bytes)? \((Rust|raw|typed|window)\)", receipt("application/RESULTS.md").decode())
    return {"counts": report["counts"], "cases": results,
            "executable_bytes": {arm.lower(): int(size.replace(",", "")) for size, arm in sizes}}


def symbol_sizes():
    sizes = {}
    for name in ("old-window", "split-window", "raw-window"):
        rows = receipt(f"split-entry/{name}.symbols", "891a340f1").decode().splitlines()
        sizes[name] = {fields[3]: int(fields[1]) for fields in map(str.split, rows)
                       if len(fields) == 4 and fields[2] in ("T", "t")}
    return sizes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--archived", action="store_true")
    mode.add_argument("--exe", type=Path, help="four-arm cursor-window-component from the retained Cargo build")
    parser.add_argument("--scope", choices=("component", "application", "split"), default="component")
    parser.add_argument("--split-exe", type=Path, help="candidate component executable with the split typed entry")
    parser.add_argument("--calls", type=int, default=2)
    parser.add_argument("--blocks", type=int, default=3)
    args = parser.parse_args()
    archive = args.archived or args.exe is None
    if args.calls < 1 or args.blocks < 1:
        parser.error("--calls and --blocks must be positive")
    if args.scope == "application":
        if args.exe:
            parser.error("the component executable runs the cloned Doc scan; use --archived for the saved server cohort")
        output = application()
    else:
        split = args.scope == "split"
        arms = ("rust", "cpp", "window", "split") if split else ARMS
        if split and not archive and args.split_exe is None:
            parser.error("fresh --scope split needs both --exe and --split-exe")
        rows = saved_component(split) if archive else fresh_component(args.exe.resolve(), args.calls, args.blocks, arms, args.split_exe)
        output = component(rows, arms)
    report = {"source": "archived observations" if archive else "fresh native component",
              "revision": "891a340f1" if args.scope == "split" else REV, "scope": args.scope, "results": output}
    if archive and args.scope == "component":
        rows = receipt("profile/instructions.tsv").decode().splitlines()
        report["instructions_per_scan_at_width_65"] = {arm: int(value) for arm, value in map(str.split, rows)}
    if archive and args.scope == "split":
        report["symbol_bytes"] = symbol_sizes()
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
