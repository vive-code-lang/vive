"""Reconcile the recorded arm order and report medians of matched process ratios."""
import argparse
from collections import Counter
import csv
from itertools import permutations
import json
from pathlib import Path
import random
import statistics

ARMS = ("stock", "serial", "parallel")
CASES = ("short", "medium", "large")


def distribution(xs):
    q25, median, q75 = statistics.quantiles(xs, n=4, method="inclusive")
    return dict(q25=q25, median=median, q75=q75)


def summarize(rows):
    rng = random.Random(20261031)
    orders = {c:list(permutations(ARMS))*4 for c in CASES}
    for order in orders.values():
        rng.shuffle(order)
    scheduled=[]
    for block in range(24):
        cases=list(CASES)
        rng.shuffle(cases)
        for case in cases:
            scheduled.extend((block+1,case,pos,arm) for pos,arm in enumerate(orders[case][block],1))
    assert [(int(r["block"]),r["case"],int(r["position"]),r["arm"]) for r in rows]==scheduled
    out={}
    for case in CASES:
        groups=[{r["arm"]:r for r in rows if r["case"]==case and int(r["block"])==b} for b in range(1,25)]
        assert Counter(orders[case])=={p:4 for p in permutations(ARMS)}
        result={}
        for metric,observe in (("wall",lambda r:int(r["wall_ns"])),
                               ("user",lambda r:int(r["user_ns"])),
                               ("system",lambda r:int(r["system_ns"])),
                               ("cpu",lambda r:int(r["user_ns"])+int(r["system_ns"]))):
            samples={arm:[observe(g[arm]) for g in groups] for arm in ARMS}
            measure={arm+"_ms":distribution([x/1e6 for x in values]) for arm,values in samples.items()}
            if metric in ("wall","cpu"):
                for first,second in (("parallel","serial"),("parallel","stock"),("serial","stock")):
                    pairs=list(zip(samples[first],samples[second],strict=True))
                    ratios=[a/b for a,b in pairs]
                    measure[first+"_over_"+second]=dict(**distribution(ratios),
                        lower_blocks=sum(r<1 for r in ratios),paired_delta_ms=statistics.median((a-b)/1e6 for a,b in pairs))
            result[metric]=measure
        result["cpu_over_wall"]={arm:distribution([(int(g[arm]["user_ns"])+int(g[arm]["system_ns"])) /
                                                   int(g[arm]["wall_ns"]) for g in groups]) for arm in ARMS}
        out[case]=result
    return out


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("rows",type=Path)
    args=p.parse_args()
    with args.rows.open(newline="") as f:
        print(json.dumps(summarize(list(csv.DictReader(f,delimiter="\t"))),indent=2))
