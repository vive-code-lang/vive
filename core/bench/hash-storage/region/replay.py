"""Reconstruct lifetime and clear-interval ratios from the same measured processes."""
import argparse
import csv
import gzip
from itertools import product
import json
from math import ceil
from pathlib import Path
from statistics import median, quantiles
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from measure import ARMS, KINDS, LAYOUTS, SIZES, model


def records(path):
    stream = path.open() if path.is_file() else gzip.open(str(path) + ".gz", "rt")
    with stream:
        return [json.loads(row) for row in stream]


def compare_table(path, blocks, field):
    with path.open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    seen = set()
    for row in rows:
        case = row["kind"], int(row["n"]), int(row["mode"]), row["layout"]
        assert case not in seen
        seen.add(case)
        values = [{arm: member[field] / member["repeats"] for arm, member in blocks[case, i].items()}
                  for i in range(8)]
        q = quantiles([p["vive"] / p["rust"] for p in values], n=4, method="inclusive")
        assert int(row["pairs"]) == len(values)
        assert [row[k] for k in ("q25", "median", "q75")] == [f"{v:.5f}" for v in q]
        for arm in ARMS:
            assert int(row[arm + "_ns"]) == round(median(p[arm] for p in values))
    assert seen == {case for case, _block in blocks}
    return len(seen)


def replay(path):
    protocol = json.loads((path / "lifetime-protocol.json").read_text())
    cases = set(product(KINDS, SIZES, (0, 1, 3, 4), LAYOUTS))
    assert set(map(tuple, protocol["cases"])) == cases
    orders = [["vive", "rust"], ["rust", "vive"]] * 4
    assert protocol["orders"] == orders and protocol["seed"] == 809327
    assert protocol["target_ms"] == 175 and protocol["calibration"] == "equal target time per arm"
    rows = records(path / "lifetime-samples.jsonl")
    by_pid = {r["pid"]: r for r in rows}
    assert len(by_pid) == len(rows)
    if (path / "intervals").is_dir():
        totals = {int(f.stem): tuple(map(int, f.read_text().split()))
                  for f in (path / "intervals").glob("*.tsv")}
    else:
        with gzip.open(path / "intervals.tsv.gz", "rt") as stream:
            values = [tuple(map(int, row.split())) for row in stream]
        totals = {pid: (count, ns) for pid, count, ns in values}
        assert len(totals) == len(values)
    assert totals.keys() == by_pid.keys()
    joined = records(path / "region-samples.jsonl")
    assert len(joined) == len(rows)
    pilots = {}
    intervals = 0
    for r, region in zip(rows, joined, strict=True):
        case = tuple(r["case"])
        n, mode = case[1:3]
        count, ns = totals[r["pid"]]
        assert count == r["repeats"] and 0 < ns <= r["elapsed_ns"]
        assert region == r | {"elapsed_ns": ns, "lifetime_ns": r["elapsed_ns"]}
        digest, duration = map(int, r["stdout"].split())
        assert duration == r["elapsed_ns"] and digest == model(n, mode)[0] * count % (1 << 64)
        assert r["status"] == 0 and not r["stderr"] and r["affinity"] == [protocol["cpu"]]
        if r["phase"] == "pilot":
            pilots.setdefault((case, r["arm"]), []).append(r)
        r["region_ns"] = ns
        intervals += count
    assert pilots.keys() == set(product(cases, ARMS))
    repeats = {}
    for key, (first, second) in pilots.items():
        count = max(1, ceil(45_000_000 / first["elapsed_ns"]))
        assert first["repeats"] == 1 and second["repeats"] == count
        repeats[key] = max(1, ceil(175_000_000 * count / second["elapsed_ns"]))
    groups = records(path / "lifetime-groups.jsonl")
    blocks, full = {}, []
    for g in groups:
        case, i = tuple(g["case"]), g["block"]
        members = [by_pid[pid] for pid in g["pids"]]
        full.extend(g["pids"])
        assert [r["arm"] for r in members] == g["order"] == orders[i]
        assert all(tuple(r["case"]) == case and r["block"] == i and r["phase"] == "full"
                   and r["repeats"] == repeats[case, r["arm"]] for r in members)
        assert g["accepted"] == all(r["cpu_wall"] >= .98 and r["sibling_ticks"] == 0 for r in members)
        if g["accepted"]:
            assert (case, i) not in blocks
            blocks[case, i] = {r["arm"]: r for r in members}
    assert len(set(full)) == len(full) and set(full) == {r["pid"] for r in rows if r["phase"] == "full"}
    assert blocks.keys() == set(product(cases, range(8)))
    return dict(lifetime_rows=compare_table(path / "lifetime-ratios.tsv", blocks, "elapsed_ns"),
                clear_rows=compare_table(path / "region-ratios.tsv", blocks, "region_ns"),
                calibrations=len(repeats), attempts=len(groups), admitted=len(blocks), samples=len(rows),
                intervals=intervals, min_admitted_cpu_wall=min(r["cpu_wall"] for p in blocks.values() for r in p.values()),
                max_admitted_sibling_ticks=max(r["sibling_ticks"] for p in blocks.values() for r in p.values()))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("data", type=Path, nargs="?", default=HERE / "results")
    data = ap.parse_args().data
    report = replay(data)
    if (data / "qualification.json").is_file():
        retained = json.loads((data / "qualification.json").read_text())
        assert all(retained[key] == value for key, value in report.items())
    print(json.dumps(report, indent=2))
