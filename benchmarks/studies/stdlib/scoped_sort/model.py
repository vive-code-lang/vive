"""Independent input, selected half, exact output order, and archive arithmetic."""
from array import array
from collections import defaultdict
import csv
from functools import cache
import io
from statistics import median, quantiles

MASK = (1 << 64) - 1


def word(index, count, shape):
    if shape == 0: return index
    if shape == 1: return count - index
    if shape == 2: return (index * 11939 + 17) % 97
    if shape == 3:
        x = ((index ^ (index >> 30)) * 13787848793156543929) & MASK
        y = ((x ^ (x >> 27)) * 10723151780598845931) & MASK
        return y ^ (y >> 31)
    if index % 32 == 0 and index + 1 < count: return index + 1
    if index % 32 == 1: return index - 1
    return index


@cache
def expected(n, cut, half, shape, direction):
    if cut > n: return False, 0xdeaddeaddeaddead, b""
    values = [word(i, n, shape) for i in range(n)]
    selected = slice(cut, n) if half else slice(0, cut)
    values[selected] = sorted(values[selected], reverse=direction == "descending")
    drained = array("Q", reversed(values))
    digest = 7
    for v in drained: digest = (33 * digest + v) & MASK
    return True, digest, drained.tobytes()


def regrade(original):
    processes = {(r["pid"], r["start_utc_ns"]): r for r in original["subjects"]}
    cells = defaultdict(list)
    for row in processes.values():
        mode = row["case"][2]
        digest, ns = map(int, row["stdout"].split())
        if digest != int(original["digests"][str(mode)]) * row["repeats"] & MASK or ns != row["elapsed_ns"] or row["status"]:
            raise ValueError("Historical child output disagrees with its recorded digest or clock")
    for group in original["groups"]:
        observations = [processes[tuple(k)] for k in group["processes"]]
        accept = all(r["cpu_wall"] >= .98 and r["sibling_ticks"] == 0 for r in observations)
        if accept != group["accepted"]: raise ValueError("Historical admission disagrees")
        if accept:
            cells[tuple(group["case"])].append({r["arm"]: r["elapsed_ns"] / r["repeats"] for r in observations})
    summary = list(csv.DictReader(io.StringIO(original["paired_tsv"]), delimiter="\t"))
    for r in summary:
        mode = original["config"]["labels"].index(r["operation"])
        values = cells["rust", int(r["n"]), mode, r["layout"]]
        quotients = [v["vive"] / v["other"] for v in values]
        q25, center, q75 = quantiles(quotients, n=4, method="inclusive")
        if ([q25, center, q75] != list(map(float, [r["q25"], r["paired_median"], r["q75"]]))
            or len(values) != int(r["pairs"])
            or any(round(median(v[arm] for v in values)) != int(r[name]) for arm, name in (("vive", "vive_ns"), ("other", "other_ns")))):
            raise ValueError(("Historical paired table disagrees", r["operation"], r["layout"]))
    return {"recorded_children": len(processes), "pilots": sum(r["phase"] == "pilot" for r in processes.values()),
            "attempted_groups": len(original["groups"]), "admitted_pairs": sum(map(len, cells.values())),
            "cells": len(summary), "paired_medians_and_quartiles": 3 * len(summary)}
