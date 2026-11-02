"""Regrade the two original prepared-destination clone clocks from their child records."""
from collections import defaultdict, deque
import csv
from functools import cache
import gzip
import itertools
import json
import math
from pathlib import Path
import random
from statistics import median, quantiles

HERE = Path(__file__).resolve().parent
MASK = (1 << 64) - 1


@cache
def history():
    with gzip.open(HERE / "originals.json.gz", "rt") as stream:
        return json.load(stream)


@cache
def digest(n, lo, hi, mode):
    value = 17
    for i in range(n):
        tag = 1000 + i - lo if lo <= i < hi else 2000 + i
        value = (value * 131 + tag) & MASK
    for i in range(hi - lo):
        value = (value * 131 + 1000 + i) & MASK
    return value


def cases(config):
    return [(role, config["case_sizes"][i], i, layout) for role, i, layout in
            itertools.product(config["baselines"], range(len(config["labels"])), config["layouts"])]


def schedule(config, blocks, seed):
    candidate = config["candidate"]
    jobs = [(case, block, [candidate, "other"] if block % 2 == 0 else ["other", candidate])
            for case in cases(config) for block in range(blocks)]
    random.Random(seed).shuffle(jobs)
    return deque(jobs)


def paired(pairs):
    ratios = [selected / other for selected, other in pairs]
    q25, center, q75 = quantiles(ratios, n=4, method="inclusive") if len(ratios) > 1 else [ratios[0]] * 3
    return {"pairs": len(pairs), "selected_ns": round(median(a for a, _ in pairs)),
            "other_ns": round(median(b for _, b in pairs)), "q25": q25, "paired_median": center, "q75": q75}


def grade(family, repo):
    data = history()[family]
    cfg, protocol = data["config"], data["protocol"]
    pilots, admitted = defaultdict(list), defaultdict(dict)
    expected = schedule(cfg, 8, cfg["seed"])
    for row in data["subjects"]:
        other, _, i, layout = row["case"]
        args, reps = cfg["case_args"][i], row["repeats"]
        role = cfg["candidate"] if row["arm"] == cfg["candidate"] else other
        if (row["argv"] != [role + "/" + layout, *args, reps] or row["role"] != role or
                row["affinity"] != [protocol["cpu"]] or row["elapsed_ns"] <= 0 or
                row["digest_sum"] != digest(*args) * reps & MASK):
            raise ValueError("archived clone child failed its original argument, affinity or digest check")
        if row["phase"] == "pilot":
            pilots[tuple(row["case"])].append(row)
    counts = {}
    for case, group in pilots.items():
        repeats = protocol["pilot_calls"]
        for left, right in zip(group[::2], group[1::2]):
            if left["repeats"] != repeats or right["repeats"] != repeats:
                raise ValueError("original clone pilot count differs")
            cpu = min(left["cpu_ns"], right["cpu_ns"])
            floor = protocol["min_pilot_service_ns"]
            if cpu >= floor:
                counts[case] = max(1, math.ceil(protocol["target_child_cpu_ns"] * repeats / cpu))
            else:
                repeats = min(repeats * 16, max(repeats * 2, math.ceil(repeats * floor / cpu)))
    used = set()
    for offer in data["offers"]:
        case, block, order = expected.popleft()
        if (case, block, order) != (tuple(offer["case"]), offer["block"], offer["order"]):
            raise ValueError("original clone pair order differs")
        children = [data["subjects"][i] for i in offer["children"]]
        if used.intersection(offer["children"]):
            raise ValueError("original clone process appears twice")
        used.update(offer["children"])
        if any(tuple(r["case"]) != case or r["block"] != block or r["arm"] != arm or
               r["repeats"] != counts[case] for r, arm in zip(children, order)):
            raise ValueError("original clone pair differs from its calibrated children")
        ok = all(r["cpu_ns"] / r["wall_ns"] >= 0.98 and r["sibling_ticks"] == 0 for r in children)
        if offer["accepted"] != ok:
            raise ValueError("original clone CPU/sibling admission differs")
        if not ok:
            expected.append((case, block, order))
            continue
        ns = {r["arm"]: r["elapsed_ns"] / r["repeats"] for r in children}
        admitted[case][block] = (ns[cfg["candidate"]], ns["other"])
    if expected or len(used) != sum(r["phase"] == "full" for r in data["subjects"]):
        raise ValueError("the original clone schedule is incomplete")
    source = repo / "core/bench/clone-from-slice/results" / data["publication"]
    with source.open() as f:
        published = list(csv.DictReader(f, delimiter="\t"))
    for case, row in zip(cases(cfg), published, strict=True):
        other, n, i, layout = case
        summary = paired(list(admitted[case].values()))
        values = (other, n, cfg["labels"][i], layout, summary["pairs"], counts[case],
                  summary["selected_ns"], summary["other_ns"], summary["q25"], summary["paired_median"], summary["q75"])
        if list(map(str, values)) != list(row.values()):
            raise ValueError(f"original clone receipts differ from {source.name}: {case}")
    return data["facts"], counts
