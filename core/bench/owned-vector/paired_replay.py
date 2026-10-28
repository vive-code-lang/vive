"""Reconstruct an eight-block, per-arm-calibrated comparison from the original processes."""
import csv
import gzip
import json
from itertools import product
from math import ceil
from statistics import median, quantiles


def records(path):
    stream = path.open() if path.is_file() else gzip.open(str(path) + ".gz", "rt")
    with stream:
        return [json.loads(line) for line in stream]


def replay(path, name, cases, seed, digest):
    protocol = json.loads((path / f"{name}-protocol.json").read_text())
    orders = [["vive", "rust"], ["rust", "vive"]] * 4
    assert protocol["orders"] == orders and set(map(tuple, protocol["cases"])) == cases
    assert protocol["seed"] == seed and protocol["target_ms"] == 175
    assert protocol["calibration"] == "equal target time per arm"
    samples = records(path / f"{name}-samples.jsonl")
    by_pid = {r["pid"]: r for r in samples}
    assert len(samples) == len(by_pid)
    pilots = {}
    for row in samples:
        kind, n, mode, _ = case = tuple(row["case"])
        value, elapsed = map(int, row["stdout"].split())
        assert row["status"] == 0 and not row["stderr"] and row["affinity"] == [protocol["cpu"]]
        assert value == digest(kind, n, mode) * row["repeats"] % (1 << 64) and elapsed == row["elapsed_ns"]
        if row["phase"] == "pilot":
            pilots.setdefault((case, row["arm"]), []).append(row)
    assert set(pilots) == set(product(cases, orders[0]))
    repeats = {}
    for key, (first, second) in pilots.items():
        assert first["repeats"] == 1
        assert second["repeats"] == max(1, ceil(45_000_000 / first["elapsed_ns"]))
        repeats[key] = max(1, ceil(175_000_000 * second["repeats"] / second["elapsed_ns"]))
    blocks = {}
    used = []
    groups = records(path / f"{name}-groups.jsonl")
    for group in groups:
        case, block = tuple(group["case"]), group["block"]
        pair = [by_pid[pid] for pid in group["pids"]]
        used.extend(group["pids"])
        assert [row["arm"] for row in pair] == group["order"] == orders[block]
        assert all(tuple(row["case"]) == case and row["block"] == block and row["phase"] == "full"
                   and row["repeats"] == repeats[case, row["arm"]] for row in pair)
        assert group["accepted"] == all(row["cpu_wall"] >= .98 and row["sibling_ticks"] == 0 for row in pair)
        if group["accepted"]:
            assert (case, block) not in blocks
            blocks[case, block] = {row["arm"]: row for row in pair}
    assert set(blocks) == set(product(cases, range(8)))
    assert len(used) == len(set(used)) and set(used) == {r["pid"] for r in samples if r["phase"] == "full"}
    with (path / f"{name}-ratios.tsv").open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    seen = set()
    for row in rows:
        case = row["kind"], int(row["n"]), int(row["mode"]), row["layout"]
        assert case not in seen and int(row["pairs"]) == 8
        seen.add(case)
        timings = [{arm: r["elapsed_ns"] / r["repeats"] for arm, r in blocks[case, i].items()} for i in range(8)]
        q = quantiles([r["vive"] / r["rust"] for r in timings], n=4, method="inclusive")
        assert [row[k] for k in ("q25", "median", "q75")] == [f"{x:.5f}" for x in q]
        assert all(int(row[k + "_ns"]) == round(median(r[k] for r in timings)) for k in orders[0])
    assert seen == cases
    admitted = [r for pair in blocks.values() for r in pair.values()]
    return dict(cells=len(seen), calibrations=len(repeats), attempts=len(groups), admitted=len(blocks),
                admitted_subjects=len(admitted), subjects=len(samples), min_cpu_wall=min(r["cpu_wall"] for r in admitted),
                max_sibling_ticks=max(r["sibling_ticks"] for r in admitted))
