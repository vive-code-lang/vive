#!/usr/bin/env python3
"""Observe checked FIFO capacity, refill, relocation and owner release at cleanup."""
import argparse
import csv
import gzip
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from prepare import ARMS, BENCH, HERE, KINDS, REPO, directory, sources

FIELDS = ("front_or_ring_capacity", "back_capacity", "live_at_close", "refills", "relocated", "owners_released")
QUICK = {("fifo_words", 4096, 1), ("fifo_owners", 1024, 3)}


def dispatch(path):
    jobs = {}
    names = {kind + "-" + arm: (kind, arm) for kind in KINDS for arm in ARMS}
    with gzip.open(path, "rt") as events:
        for line in events:
            event = json.loads(line)
            pid = event.get("pid")
            if event["event"] == "launch":
                args = event["argv"]
                role = names.get(Path(args[0]).name)
                if role:
                    kind, arm = role
                    jobs[pid] = {"cell": (kind, int(args[1]), int(args[2]), arm), "pid": pid}
            elif pid in jobs and event["event"] == "output":
                jobs[pid]["values"] = list(map(int, event["stdout"].split()))
            elif pid in jobs and event["event"] == "exit":
                jobs[pid]["status"] = event["status"]
    if len(jobs) != 160 or any(j["status"] for j in jobs.values()):
        raise ValueError("The original capacity dispatch does not contain 160 successful calls.")
    return {j["cell"]: j for j in jobs.values()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / "vive-fifo-capacity")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--recorded", action="store_true")
    args = parser.parse_args()
    base = directory(args.cache)
    source = sources(args.repo.resolve(), base) / BENCH
    sys.path.insert(0, str(source))
    import capacity

    original = dispatch(source / "results/capacity-dispatch.jsonl.gz")
    products = base / "products"
    if not args.recorded and not products.is_dir():
        subprocess.run([sys.executable, HERE / "prepare.py", "--repo", args.repo, "--cache", args.cache], check=True)
    with (source / "results/capacity/capacities.tsv").open() as f:
        table = list(csv.DictReader(f, delimiter="\t"))
    rows = []
    for saved in table:
        kind, n, mode, arm = saved["case"], int(saved["n"]), int(saved["mode"]), saved["arm"]
        if not args.full and not args.recorded and (kind, n, mode) not in QUICK:
            continue
        cell = kind, n, mode, arm
        released = n if kind == "fifo_owners" else 0
        expected = [capacity.digest(kind, n, mode), *capacity.expected(n, mode, arm), released]
        historical = original[cell]
        if historical["values"] != expected or expected[1:] != [int(saved[name]) for name in FIELDS]:
            raise ValueError(f"The retained process, lifecycle oracle and table differ at {cell}.")
        values = historical["values"]
        if not args.recorded:
            output = subprocess.check_output([products / "measured" / (kind + "-" + arm), str(n), str(mode)],
                                             text=True)
            values = list(map(int, output.split()))
            if values != expected:
                raise ValueError(f"The source-built instrumented program differs at {cell}: {values}")
        rows.append(dict(case=kind, n=n, mode=mode, arm=arm, digest=values[0],
                         original_pid=historical["pid"], **dict(zip(FIELDS, values[1:], strict=True))))
    scope = "recorded" if args.recorded else "full" if args.full else "quick"
    folder = (args.artifacts or base / ("observations-" + scope)).resolve()
    folder.mkdir(parents=True, exist_ok=True)
    result = dict(scope=scope, rows=rows, native_snapshots=0 if args.recorded else len(rows),
                  historical_process_outputs_checked=len(rows), owner_identities_checked=sum(r["owners_released"] for r in rows))
    if not args.recorded:
        result["products"] = json.loads((products / "products.json").read_text())
    (folder / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"{scope}: {len(rows)} snapshots, {result['owner_identities_checked']} FIFO-ordered owner releases")


if __name__ == "__main__":
    main()
