"""Regrade the original shuffled pairs, including every failed attempt and retry."""
from collections import defaultdict, deque
import csv
import gzip
import io
import json
import math
from pathlib import Path
import random
from statistics import median, quantiles

HERE = Path(__file__).resolve().parent


def recount():
    history = json.loads(gzip.decompress((HERE / "source/history.json.gz").read_bytes()))
    spec, children, attempts = history["protocol"], history["subjects"], history["groups"]
    cases = [tuple(case) for case in spec["cases"]]
    orders = [tuple(order) for order in spec["orders"]]
    by_key = {(s["pid"], s["start_utc_ns"]): s for s in children}
    pilots = [s for s in children if s["phase"] == "pilot"]
    expected_pilots = [(case, arm) for case in cases for arm in orders[0]]
    assert [(tuple(s["case"]), s["arm"]) for s in pilots] == expected_pilots
    calls = {case: max(1, math.ceil(spec["target_fastest_timed_region_ns"] * spec["pilot_repeats"] /
             min(s["elapsed_ns"] for s in pilots if tuple(s["case"]) == case))) for case in cases}
    for s in children:
        case = tuple(s["case"])
        count, size, wall, thread = map(int, s["stdout"].split())
        assert s["status"] == 0 and not s["stderr"] and s["affinity"] == [spec["cpu"]]
        assert count == s["repeats"] == (spec["pilot_repeats"] if s["phase"] == "pilot" else calls[case])
        assert size == 8 * spec["inputs"][case[1]][0] and (wall, thread) == (s["elapsed_ns"], s["timed_cpu_ns"])
        assert min(wall, thread) > 0 and s["timed_cpu_wall"] == thread / wall
    scheduled = [(case, block, order) for case in cases for block, order in enumerate(orders)]
    random.Random(spec["seed"]).shuffle(scheduled)
    pending, used, panels, admitted = deque(scheduled), set(), defaultdict(dict), []
    for group in attempts:
        case, block, order = pending.popleft()
        assert (tuple(group["case"]), group["block"], tuple(group["order"])) == (case, block, order)
        keys = [tuple(key) for key in group["processes"]]
        assert not used.intersection(keys)
        used.update(keys)
        pair = [by_key[key] for key in keys]
        assert [(tuple(s["case"]), s["block"], s["arm"], s["phase"]) for s in pair] == [
            (case, block, arm, "full") for arm in order]
        accepted = all(s["cpu_wall"] >= .98 and s["timed_cpu_wall"] >= .98 and s["sibling_ticks"] == 0
                       for s in pair)
        assert group["accepted"] == accepted
        if accepted:
            panels[case][block] = {s["arm"]: s["elapsed_ns"] / s["repeats"] for s in pair}
            admitted.extend(pair)
        else:
            pending.append((case, block, order))
    assert not pending and used == {k for k, s in by_key.items() if s["phase"] == "full"}
    output = io.StringIO()
    writer = csv.writer(output, delimiter="\t", lineterminator="\n")
    writer.writerow(["kind", "shape", "comparator", "layout", "pairs", "calls_per_child",
                     "candidate_ns", "comparator_ns", "q25_ratio", "median_ratio", "q75_ratio"])
    for case in cases:
        panel = panels[case]
        assert set(panel) == set(range(len(orders)))
        rows = panel.values()
        ratios = [r["selected"] / r["other"] for r in rows]
        writer.writerow([*case, len(rows), calls[case], round(median(r["selected"] for r in rows)),
                         round(median(r["other"] for r in rows)), *quantiles(ratios, n=4, method="inclusive")])
    assert output.getvalue() == history["paired"]
    facts = {"cells": len(cases), "pilots": len(pilots), "subjects": len(children), "attempts": len(attempts),
             "admitted": len(admitted) // 2, "min_cpu_wall": min(s["cpu_wall"] for s in admitted),
             "min_region_cpu_wall": min(s["timed_cpu_wall"] for s in admitted),
             "max_sibling_ticks": max(s["sibling_ticks"] for s in admitted)}
    assert facts == history["qualification"]
    return {"mode": "historical", "qualification": facts, "controls": len(history["controls"]),
            "rows": list(csv.DictReader(io.StringIO(output.getvalue()), delimiter="\t"))}
