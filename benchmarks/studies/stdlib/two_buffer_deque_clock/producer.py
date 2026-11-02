"""Fixed calibration/freeze and separate complete 2,304-sample cohort. No row exclusions."""
import argparse
import csv
import itertools
import json
import os
from pathlib import Path
import platform
import random
import sys

from journal import run, utc
from oracle import MASK, cells, expected
from prepare import ARMS

SEED = 20261026
TARGET_NS = 180_000_000
CALIBRATION_REPEATS = 16


def invoke(products, journal, cell, arm, repeats):
    kind, n, mode = cell
    p = run(journal, [products / f"{kind}-{arm}", n, mode, repeats])
    digest, ns = map(int, p.stdout.split())
    assert digest == ((expected(*cell)["digest"] * repeats) & MASK), (cell, arm, repeats, digest)
    assert ns > 0, (cell, arm, ns)
    return ns, digest


def calibrate(args):
    products, out = args.products.resolve(), args.out.resolve()
    checks = json.loads((products / "checks.json").read_text())
    assert checks["status"] == "passed"
    out.mkdir(parents=True, exist_ok=False)
    for cell in cells():
        expected(*cell)  # Finish Python oracle work before any calibration child.
    journal = out / "commands.jsonl"
    per_cell = {cell: [] for cell in cells()}
    started = utc()
    with (out / "calibration.tsv").open("x") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(("pass", "kind", "n", "mode", "arm", "repeats", "elapsed_ns", "digest"))
        for pass_index, order in enumerate((ARMS, tuple(reversed(ARMS)))):
            for cell in cells():
                for arm in order:
                    ns, digest = invoke(products, journal, cell, arm, CALIBRATION_REPEATS)
                    writer.writerow((pass_index, *cell, arm, CALIBRATION_REPEATS, ns, digest))
                    f.flush()
                    per_cell[cell].append(ns)
    rng = random.Random(SEED)
    counts, orders = {}, {}
    for cell in cells():
        fastest = min(per_cell[cell])
        needed = max(1, (TARGET_NS * CALIBRATION_REPEATS + fastest - 1) // fastest)
        counts[cell] = 1 << (needed - 1).bit_length()
        permutations = list(itertools.permutations(ARMS))
        rng.shuffle(permutations)
        orders[cell] = permutations
    rows = []
    for block in range(24):
        cohort = cells()
        rng.shuffle(cohort)
        for cell in cohort:
            for position, arm in enumerate(orders[cell][block]):
                rows.append(dict(block=block, kind=cell[0], n=cell[1], mode=cell[2],
                                 position=position, arm=arm, repeats=counts[cell]))
    plan = dict(status="calibration-frozen", created_utc=utc(), calibration_start_utc=started,
                pid=os.getpid(), argv=sys.argv, cwd=str(Path.cwd()),
                products=str(products), checks=checks, host_window=args.host_window,
                cpu=args.cpu, platform=platform.platform(), seed=SEED, target_ns=TARGET_NS,
                calibration_repeats=CALIBRATION_REPEATS, calibration_passes=2,
                rows=rows, sample_count=2304,
                rule="All rows retained; no adaptive recalibration, replacement or exclusion.")
    with (out / "plan.json").open("x") as f:
        json.dump(plan, f, indent=2)
        f.write("\n")


def cohort(args):
    out = args.out.resolve()
    plan = json.loads((out / "plan.json").read_text())
    products = Path(plan["products"])
    if args.products.resolve() != products:
        raise ValueError("Products differ from the frozen calibration plan")
    if args.cpu != plan["cpu"]:
        raise ValueError("CPU differs from frozen calibration")
    for cell in cells():
        expected(*cell)  # No first-use oracle computation between measured arms.
    journal = out / "commands.jsonl"
    receipt = dict(status="running", start_utc=utc(), pid=os.getpid(),
                   argv=sys.argv, cwd=str(Path.cwd()),
                   host_window=args.host_window, calibration_host_window=plan["host_window"],
                   sample_count=2304, retained_samples=0)
    with (out / "run.json").open("x") as f:
        json.dump(receipt, f, indent=2)
        f.write("\n")
    below_target = 0
    try:
        with (out / "timings.tsv").open("x") as f:
            writer = csv.writer(f, delimiter="\t", lineterminator="\n")
            writer.writerow(("block", "kind", "n", "mode", "position", "arm", "repeats", "elapsed_ns", "digest"))
            for row in plan["rows"]:
                cell = row["kind"], row["n"], row["mode"]
                ns, digest = invoke(products, journal, cell, row["arm"], row["repeats"])
                writer.writerow((row["block"], *cell, row["position"], row["arm"], row["repeats"], ns, digest))
                f.flush()
                receipt["retained_samples"] += 1
                below_target += ns < TARGET_NS
        receipt["status"] = "complete"
    finally:
        if receipt["status"] != "complete":
            receipt["status"] = "incomplete"
        receipt.update(end_utc=utc(), below_target_samples=below_target, exclusions=0,
                       scope="container lifecycle microbenchmark; not actual DefraDB")
        (out / "run.json").write_text(json.dumps(receipt, indent=2) + "\n")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    phase = parser.add_mutually_exclusive_group(required=True)
    phase.add_argument("--calibrate", action="store_true")
    phase.add_argument("--run", action="store_true")
    parser.add_argument("--products", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--host-window", required=True, help="parent's actual admission/release source")
    parser.add_argument("--cpu", type=int)
    args = parser.parse_args(argv)
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    (calibrate if args.calibrate else cohort)(args)


if __name__ == "__main__":
    main()
