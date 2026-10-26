"""Reconcile order and calculate inclusive quartiles of the saved Linux process rows."""
import argparse
import csv
import json
from pathlib import Path
import random
import statistics

CASES = ("short", "medium", "large")


def quartiles(xs):
    q25, median, q75 = statistics.quantiles(xs, n=4, method="inclusive")
    return dict(q25=q25, median=median, q75=q75)


def summarize(rows):
    rng=random.Random(20261031)
    planned={}
    for name in CASES:
        orders=[("stock","vive"),("vive","stock")]*12
        rng.shuffle(orders)
        planned[name]=orders
    sequence=[]
    for block in range(24):
        names=list(CASES)
        rng.shuffle(names)
        for name in names:
            for pos,arm in enumerate(planned[name][block],1):
                sequence.append((block+1,name,pos,arm))
    assert [(int(r["block"]),r["case"],int(r["position"]),r["arm"]) for r in rows]==sequence
    out={}
    for name in CASES:
        group=[{r["arm"]:r for r in rows if r["case"]==name and int(r["block"])==i} for i in range(1,25)]
        case=out[name]={}
        for metric in ("wall","user","system","cpu"):
            def value(r):
                return int(r["user_ns"])+int(r["system_ns"]) if metric=="cpu" else int(r[metric+"_ns"])
            merged=case[metric]={arm+"_ms":quartiles([value(b[arm])/1e6 for b in group]) for arm in ("stock","vive")}
            if metric in ("wall","cpu"):
                ratios=[value(b["vive"])/value(b["stock"]) for b in group]
                merged["paired_vive_stock"]=quartiles(ratios)
                merged["lower_blocks"]=sum(x<1 for x in ratios)
                merged["paired_delta_ms"]=statistics.median((value(b["vive"])-value(b["stock"]))/1e6 for b in group)
        case["cpu_over_wall"]={arm:quartiles([(int(b[arm]["user_ns"])+int(b[arm]["system_ns"]))/int(b[arm]["wall_ns"])
                                            for b in group]) for arm in ("stock","vive")}
    return out


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("rows",type=Path)
    args=p.parse_args()
    with args.rows.open(newline="") as f:
        print(json.dumps(summarize(list(csv.DictReader(f,delimiter="\t"))),indent=2))
