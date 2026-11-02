"""Regrade the original application table and the same three-role CPU clock."""
import csv
import io
import itertools
import json
from collections import Counter
from pathlib import Path
import statistics
import subprocess

REVISION = "aee1cbbf4e5b9104f01e86ffb385ac1625971a9a"
RESULTS = "core/bench/optimizer/export-placement/results"
ROLES = ("stock", "prior", "vive")
STREAMS = {"ilv0_rst.jls": (12, 33792), "ilv1_rst.jls": (12, 33792),
           "t8c1e0.jls": (3, 196608), "t16e0.jls": (4, 131072)}


def table(repo, name):
    text = subprocess.check_output(["git", "-C", repo, "show", f"{REVISION}:{RESULTS}/{name}.tsv"], text=True)
    return list(csv.DictReader(io.StringIO(text), delimiter="\t"))


def witness(name, scope):
    repeats, size = STREAMS[name]
    return [1, repeats, repeats, repeats * size] if scope == "decoder" else []


def grade(cells, per_order):
    outcomes = []
    expected = [(name, scope) for name in STREAMS for scope in ("decoder", "command")]
    if [(c["file"], c["scope"]) for c in cells] != expected:
        raise ValueError("incomplete stream or clock scope")
    for cell in cells:
        name, scope = cell["file"], cell["scope"]
        rows = cell["rows"]
        accepted = [r for r in rows if r["idle"] >= 0.9 * r["total"]]
        orders = Counter(tuple(r["order"]) for r in accepted)
        if (orders != Counter({p: per_order for p in itertools.permutations(ROLES)})
                or cell["witness"] != witness(name, scope) or cell["rounds"] != len(rows)
                or cell["admitted"] != len(accepted)):
            raise ValueError((name, scope, "order, sibling or output witness"))
        pairs = [r["vive"] / r["prior"] for r in accepted]
        q25, median, q75 = statistics.quantiles(pairs, n=4, method="inclusive")
        outcomes.append({"input": name, "scope": scope, "offered": len(rows), "groups": len(accepted),
                         "witness": cell["witness"], "median_hint_over_default": median, "q25": q25,
                         "q75": q75, "groups_hint_faster": sum(x < 1 for x in pairs),
                         "median_hint_over_stock": statistics.median(r["vive"] / r["stock"] for r in accepted)})
    offers, accepts = (sum(row[field] for row in outcomes) for field in ("offered", "groups"))
    return {"cells": outcomes, "offered_triads": offers, "admitted_triads": accepts,
            "timed_child_processes": 3 * offers, "admitted_child_processes": 3 * accepts}


def history(repo, original_tape=None):
    published = table(repo, "application")
    samples = table(repo, "application-samples")
    cells = []
    for group in published:
        name, scope = group["input"], group["scope"]
        rows = []
        for sample in (s for s in samples if (s["input"], s["scope"]) == (name, scope)):
            row = {"order": sample["order"].split(","), "total": int(sample["total_ticks"]),
                   "idle": int(sample["idle_ticks"]), "stock": int(sample["stock_cpu_ns"]),
                   "prior": int(sample["default_cpu_ns"]), "vive": int(sample["root_hint_cpu_ns"])}
            if int(sample["trial"]) != len(rows) or int(sample["accepted"]) != (row["idle"] >= 0.9 * row["total"]):
                raise ValueError((name, scope, "original admission"))
            rows.append(row)
        cells.append({"file": name, "scope": scope, "witness": witness(name, scope),
                      "rounds": len(rows), "admitted": int(group["groups"]), "rows": rows})
    if original_tape:
        original = json.loads(Path(original_tape).read_bytes())
        if [{key: row[key] for key in cells[0]} for row in original] != cells:
            raise ValueError("the original physical timing tape differs from the public table")
    result = grade(cells, 6)
    for row, original in zip(result["cells"], published):
        for field in ("median_hint_over_default", "q25", "q75", "median_hint_over_stock"):
            if f"{row[field]:.6f}" != original[field]:
                raise ValueError((row["input"], row["scope"], field))
        if row["groups_hint_faster"] != int(original["groups_hint_faster"]):
            raise ValueError((row["input"], row["scope"], "faster groups"))
    return result

