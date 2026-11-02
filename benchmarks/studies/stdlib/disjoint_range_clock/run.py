"""Replay the marked elapsed clock for two reversals on a fresh 65,536-word root."""
import argparse
from collections import deque
import csv
import gzip
import json
import math
import os
from pathlib import Path
import random
import statistics
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from products import HERE, INPUT, ROOT

sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.child_clock import MASK, busy, observe


def gold(operands):
    n, first, end, second, stop, nested, loops = operands
    words = [5 * i + 11 for i in range(n)]
    visits = 0
    for i in range(loops):
        offset = (i & 1) + nested
        a, b, c, d = (x + offset for x in (first, end, second, stop))
        if b <= c or d <= a:
            words[a:b] = reversed(words[a:b])
            words[c:d] = reversed(words[c:d])
            visits += 2
    for word in reversed(words):
        visits = (33 * visits + word) & MASK
    return visits


def summarized(pairs):
    cells = []
    for i, shape in enumerate(INPUT["inputs"]):
        for layout in INPUT["layouts"]:
            rows = [r for r in pairs if r["case"] == i and r["layout"] == layout and r["accepted"]]
            rates = [{p["role"]: p["region_ns"] / p["calls"] for p in r["children"]} for r in rows]
            ratios = [x["vive"] / x["rust"] for x in rates]
            q1, center, q3 = statistics.quantiles(ratios, n=4, method="inclusive")
            cells.append(dict(operation=shape["name"], layout=layout, pairs=len(rows),
                              calls_per_child=rows[0]["children"][0]["calls"],
                              median_batch_ns={role: round(statistics.median(x[role] for x in rates)) for role in ("vive", "rust")},
                              paired_ratio=center, quartiles=[q1, q3], operations_per_batch=shape["argv"][-1]))
    return cells


def historical():
    original = json.loads(gzip.decompress((HERE / "original.json.gz").read_bytes()))
    children = {}
    for r in original["children"]:
        _, n, mode, layout = r["case"]
        shape = INPUT["inputs"][mode]
        argv = [r["role"] + "-" + layout, *map(str, shape["argv"]), str(r["repeats"])]
        digest, duration = map(int, r["stdout"].split())
        if n != shape["argv"][0] or r["argv"] != argv or r["status"] or r["affinity"] != [original["original_cpu"]]:
            raise ValueError(f"original process {r['pid']} changed its complete argument or status observation")
        if digest != (shape["digest"] * r["repeats"]) & MASK or duration != r["elapsed_ns"] or duration <= 0:
            raise ValueError(f"original process {r['pid']} changed the folded root or region duration")
        children[(r["pid"], r["start_utc_ns"])] = r
    pairs = []
    for g in original["groups"]:
        selected = [children[tuple(key)] for key in g["processes"]]
        accepted = all(r["cpu_wall"] >= .98 and r["sibling_ticks"] == 0 for r in selected)
        if accepted != g["accepted"] or [r["arm"] for r in selected] != g["order"]:
            raise ValueError("the original pair admission or execution order changed")
        pairs.append(dict(case=g["case"][2], layout=g["case"][3], block=g["block"], accepted=accepted,
                          children=[dict(role=r["role"], calls=r["repeats"], region_ns=r["elapsed_ns"]) for r in selected]))
    cells = summarized(pairs)
    table = list(csv.DictReader((HERE / "original-paired.tsv").read_text().splitlines(), delimiter="\t"))
    for cell, row in zip(cells, table, strict=True):
        observed = (cell["operation"], cell["layout"], cell["pairs"], cell["calls_per_child"],
                    *cell["median_batch_ns"].values(), cell["quartiles"][0], cell["paired_ratio"], cell["quartiles"][1])
        expected = (row["operation"], row["layout"], *[int(row[k]) for k in ("pairs", "calls_per_child", "vive_ns", "other_ns")],
                    *[float(row[k]) for k in ("q25", "paired_median", "q75")])
        if observed != expected:
            raise ValueError(f"original paired summary changed for {cell['operation']} / {cell['layout']}")
    return dict(historical=True, children=len(children), pilots=sum(r["phase"] == "pilot" for r in children.values()),
                attempted_pairs=len(pairs), admitted_pairs=sum(p["accepted"] for p in pairs), cells=cells)


def sibling_of(cpu):
    text = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read_text().strip()
    siblings = set()
    for item in text.split(","):
        bounds = list(map(int, item.split("-")))
        siblings.update(range(bounds[0], bounds[-1] + 1))
    return next(iter(siblings - {cpu}), None)


def fresh(a, archive):
    products = a.cache.resolve() / "products"
    if not (products / "vive-clock-first").is_file():
        subprocess.run([sys.executable, HERE / "products.py", "--cache", a.cache], check=True)
    if a.cpu is not None:
        os.sched_setaffinity(0, {a.cpu})
    a.sibling = sibling_of(a.cpu) if a.cpu is not None else None
    cells = [(i, layout) for i in range(len(INPUT["inputs"])) for layout in INPUT["layouts"]]
    counts = {}
    controls, pilots = [], []
    for i, layout in cells:
        shape = INPUT["inputs"][i]
        for role in ("vive", "rust"):
            proc = products / (role + "-" + layout + "-control")
            digest, marks = map(int, subprocess.check_output([proc, *map(str, shape["argv"]), "1"]).split())
            if digest != shape["digest"] or marks != 1:
                raise ValueError(f"{role} / {layout} failed the full root or the one-clock-boundary control")
            controls.append(dict(case=i, layout=layout, role=role, digest=digest, marked_batches=marks))
        if a.full and not a.original_calls:
            calls = 64
            while True:
                measurements = [observe(a, products / (role + "-" + layout), shape["argv"], calls, shape["digest"])
                                for role in ("vive", "rust")]
                pilots.append(dict(case=i, layout=layout, calls=calls, children=measurements))
                service = min(p["child_cpu_ns"] for p in measurements)
                if service >= 30_000_000:
                    counts[i, layout] = max(1, math.ceil(175_000_000 * calls / service))
                    break
                calls = min(calls * 16, max(calls * 2, math.ceil(calls * 30_000_000 / service)))
        elif a.full:
            counts[i, layout] = next(r["calls_per_child"] for r in archive["cells"]
                                      if r["layout"] == layout and r["operation"] == shape["name"])
        else:
            counts[i, layout] = 16
    jobs = [(i, layout, block) for i, layout in cells for block in range(8 if a.full else 2)]
    random.Random(a.seed).shuffle(jobs)
    queue, pairs = deque(jobs), []
    while queue:
        i, layout, block = queue.popleft()
        shape = INPUT["inputs"][i]
        if a.full and a.sibling is not None:
            previous = busy(a.sibling)
            while True:
                time.sleep(.075)
                current = busy(a.sibling)
                if current == previous:
                    break
                previous = current
        roles = ("vive", "rust") if block % 2 == 0 else ("rust", "vive")
        samples = [dict(role=role, **observe(a, products / (role + "-" + layout), shape["argv"],
                                             counts[i, layout], shape["digest"])) for role in roles]
        accepted = all(s["sibling_ticks"] == 0 and (not a.full or s["cpu_wall"] >= .98) for s in samples)
        pairs.append(dict(case=i, layout=layout, block=block, accepted=accepted, children=samples))
        if not accepted:
            queue.append((i, layout, block))
    return dict(historical=False, full=a.full, original_calls=a.original_calls, seed=a.seed, cpu=a.cpu,
                sibling=a.sibling, controls=controls, pilots=pilots, attempted_pairs=len(pairs),
                admitted_pairs=len(jobs), pairs=pairs, cells=summarized(pairs))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_DISJOINT_RANGE_CLOCK", ROOT / ".research-cache/benchmarks/disjoint-range-clock")))
    p.add_argument("--historical", action="store_true", help="regrade all original child, admission and paired records")
    p.add_argument("--full", action="store_true", help="eight admitted matched blocks per cell and original CPU calibration")
    p.add_argument("--original-calls", action="store_true", help="in full mode use the historical calibrated per-cell call counts")
    p.add_argument("--cpu", type=int, help="pin both children and observe the sibling CPU")
    p.add_argument("--seed", type=int, default=INPUT["seed"])
    p.add_argument("--output", type=Path)
    a = p.parse_args()
    for shape in INPUT["inputs"]:
        if gold(shape["argv"]) != shape["digest"]:
            raise ValueError(f"the independent full-root oracle differs for {shape['name']}")
    archive = historical()
    if a.full and a.cpu is None and not a.historical:
        a.cpu = min(os.sched_getaffinity(0))
    result = archive if a.historical else fresh(a, archive)
    if a.output:
        a.output.parent.mkdir(parents=True, exist_ok=True)
        a.output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{result['admitted_pairs']} admitted checked/Rust pairs across {len(result['cells'])} clock cells")
    for cell in result["cells"]:
        print(f"{cell['operation']} {cell['layout']}  {cell['paired_ratio']:.3f}×")


if __name__ == "__main__":
    main()
