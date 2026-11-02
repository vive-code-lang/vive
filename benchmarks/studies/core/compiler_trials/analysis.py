"""Compute the original paired, per-block compiler source and same-source contrasts."""
import math
import random
from statistics import mean


def estimates(rows, groups):
    values = {(r["case"], r["arm"], r["block"]): math.log(r["wall_ns"]) for r in rows}
    blocks = sorted({r["block"] for r in rows})
    cases = {r["case"] for r in rows}
    arms = {r["arm"] for r in rows}
    contrasts = ({"release": {"S": .5, "T": .5, "N": -.5, "A": -.5},
                  "stock-null": {"N": 1, "A": -1}, "release-null": {"T": 1, "S": -1}}
                 if arms == set("ANST") else {"release": {"T": 1, "N": -1}})
    rng = random.Random(511744)
    indices = [rng.choices(range(len(blocks)), k=len(blocks)) for _ in range(6000)]
    result = {}
    for name, tags in {**{k: [k] for k in sorted(cases)}, **groups}.items():
        if not set(tags) <= cases:
            continue
        result[name] = {}
        for label, weights in contrasts.items():
            panel = [mean(sum(w * values[tag, arm, block] for arm, w in weights.items()) for tag in tags)
                     for block in blocks]
            draws = sorted(sum(panel[i] for i in sample) / len(blocks) for sample in indices)
            result[name][label] = [round(100 * math.expm1(v), 2) for v in (mean(panel), draws[150], draws[5850])]
    return result
