"""The independent result and paired-clock grades for the slice match histories."""
from collections import defaultdict
from functools import cache
import gzip
import json
from pathlib import Path
from statistics import median, quantiles
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.measure import median_interval

MASK = (1 << 64) - 1
STUDIES = {
    "whole": "stdlib-slice-match-lifecycle-clock",
    "query": "stdlib-slice-match-prepared-clock",
    "blocks": "stdlib-slice-match-grouped-clock",
    "edges": "stdlib-slice-match-edge-clock",
}
QUICK = {
    "whole": [("match_word", 4096, 2, "clock-first"), ("match_owner", 65536, 6, "kernel-first")],
    "query": [("query_word", 65536, 2, "clock-first"), ("query_owner", 4096, 4, "kernel-first")],
    "blocks": [("query_word", 65536, 2, "kernel-first"), ("query_owner", 4096, 3, "clock-first")],
    "edges": [("query_word", 4096, 4, "clock-first"), ("query_owner", 65536, 8, "kernel-first")],
}


@cache
def histories():
    with gzip.open(HERE / "original-observations.json.gz", "rt") as source:
        return json.load(source)


def answer(panel, n, mode):
    if panel == "edges":
        if mode == 0:
            return 7
        sizes = (0, 0, 1, 7, 8, 9, 32)
        length = min(n, sizes[mode]) if mode < len(sizes) else n // 2
        mismatch = {7: 0, 8: 7, 9: 8, 10: length // 2}.get(mode, length)
        return 13 + (mismatch >= length)
    query = {0: 7, 1: 13 + (n > 0), 4: 13 + (n // 2 == 0),
             5: 97 + n - n // 2, 7: 13 + (n < 2)}.get(mode, 14)
    if panel != "whole":
        return query
    total = 7 * n + 33 * n * (n - 1) // 2
    if mode == 7 and n:
        total -= 7 + 33 * (n - 1)
    return (33 * total + query) & MASK


def comparisons(roles):
    if "bulk" in roles:
        return [("bulk", "after")]
    if "after" in roles:
        return [("after", role) for role in ("before", "cpp", "rust")]
    if "group" in roles:
        return [("group", "scalar"), ("scalar", "rust"), ("group", "rust")]
    return [("vive", "rust")]


def grade(panel, protocol, children, groups):
    cpu = protocol["cpu"]
    for child in children:
        kind, n, mode, layout = child["case"]
        argv = [f"{kind}-{child['arm']}-{layout}", str(n), str(mode), str(child["repeats"])]
        witness = [answer(panel, n, mode) * child["repeats"] & MASK, child["elapsed_ns"]]
        if (child["status"] or child["stderr"] or child["affinity"] != [cpu]
                or [Path(child["argv"][0]).name, *child["argv"][1:]] != argv
                or list(map(int, child["stdout"].split())) != witness or child["elapsed_ns"] <= 0):
            raise ValueError(f"invalid {panel} child {child['pid']}")

    full = iter(r for r in children if r["phase"] == "full")
    accepted = defaultdict(dict)
    for group in groups:
        case, block, order = tuple(group["case"]), group["block"], group["order"]
        rows = [next(full) for _ in order]
        if ([r["pid"] for r in rows] != group["pids"] or [r["arm"] for r in rows] != order
                or any(tuple(r["case"]) != case or r["block"] != block for r in rows)
                or order != protocol["orders"][block]):
            raise ValueError(f"{panel} group does not match its launched children")
        eligible = all(r["cpu_wall"] >= 0.98 and r["sibling_ticks"] == 0 for r in rows)
        if group["accepted"] != eligible:
            raise ValueError(f"{panel} group admission differs")
        if eligible:
            if block in accepted[case]:
                raise ValueError(f"{panel} admitted the same block twice")
            accepted[case][block] = {r["arm"]: r["elapsed_ns"] / r["repeats"] for r in rows}
    if next(full, None) is not None:
        raise ValueError(f"{panel} has unassigned full children")

    results = []
    for kind, n, mode, layout in protocol["cases"]:
        blocks = accepted[kind, n, mode, layout]
        if len(blocks) != len(protocol["orders"]):
            raise ValueError(f"{panel} has an incomplete balanced schedule")
        for arm, other in comparisons(protocol["modes"]):
            left = [row[arm] for row in blocks.values()]
            right = [row[other] for row in blocks.values()]
            ratios = [a / b for a, b in zip(left, right, strict=True)]
            lo, mid, hi = quantiles(ratios, n=4, method="inclusive")
            results.append(dict(kind=kind, n=n, mode=mode, layout=layout, arm=arm, relative_to=other,
                                blocks=len(blocks), arm_ns=median(left), other_ns=median(right),
                                q25=lo, median=mid, q75=hi, interval95=median_interval(ratios)))
    return dict(cells=len(protocol["cases"]), children=len(children),
                pilots=sum(r["phase"] == "pilot" for r in children), offered_groups=len(groups),
                accepted_groups=sum(g["accepted"] for g in groups), comparisons=results)


def regrade(panel):
    history = histories()[panel]
    result = grade(panel, history["protocol"], history["children"], history["groups"])
    key = lambda r: (r["kind"], int(r["n"]), int(r["mode"]), r["layout"],
                     r.get("arm", "vive"), r.get("relative_to", "rust"))
    rows = {key(r): r for r in result["comparisons"]}
    for original in history["table"]:
        row = rows.pop(key(original))
        names = ("arm_ns", "other_ns") if "arm" in original else ("vive_ns", "rust_ns")
        if (int(original.get("blocks", original.get("pairs"))) != row["blocks"]
                or any(original[k] != f"{row[k]:.5f}" for k in ("q25", "median", "q75"))
                or any(original[old] != f"{row[new]:.0f}" for old, new in zip(names, ("arm_ns", "other_ns")))):
            raise ValueError(f"{panel} saved ratio differs for {key(original)}")
    if rows:
        raise ValueError(f"{panel} has ratios absent from its original table")
    return result
