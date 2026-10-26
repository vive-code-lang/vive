"""Summarize the 24 complete-command blocks and the matched linked executable sizes."""
import argparse
from collections import Counter
import json
from pathlib import Path
from statistics import median, quantiles
import subprocess

from run import ARMS, BLOCKS, CASES, MODES


def paired(a, b):
    values = [x/y for x,y in zip(a,b,strict=True)]
    q1, q2, q3 = quantiles(values, n=4, method="inclusive")
    return {"median":q2, "iqr":[q1,q3], "faster":sum(x<1 for x in values)}


def summarize(work):
    metadata = json.loads((work/"metadata.json").read_text())
    rows = [json.loads(line) for line in (work/"runs.jsonl").read_text().splitlines()]
    assert len(rows) == (1+BLOCKS)*len(CASES)*len(MODES)*len(ARMS)
    assert all(row["exit"] == 0 and not row["stderr"] for row in rows)
    result = {}
    for case in CASES:
        for mode in MODES:
            trial = [r for r in rows if r["case"]==case and r["sink"]==mode and r["block"]]
            by_block = [[r for r in trial if r["block"]==i] for i in range(1,BLOCKS+1)]
            orders = Counter(tuple(r["arm"] for r in group) for group in by_block)
            assert len(orders) == 6 and set(orders.values()) == {4}
            wall = {arm:[r["wall_ns"] for group in by_block for r in group if r["arm"]==arm] for arm in ARMS}
            cpu = {arm:[r["system_ns"]+r["user_ns"] for group in by_block for r in group if r["arm"]==arm] for arm in ARMS}
            result[case+"/"+mode] = {
                "wall_ms":{arm: median(wall[arm])/1e6 for arm in ARMS},
                "wall":{a:paired(wall["vive"],wall[a]) for a in ("stock","control")},
                "cpu":{a:paired(cpu["vive"],cpu[a]) for a in ("stock","control")},
            }
    sizes = {}
    for arm, name in metadata["bins"].items():
        file = Path(name)
        fields = subprocess.check_output(["size","-A",file],text=True).splitlines()
        text_size, = [int(line.split()[1]) for line in fields if line.startswith(".text ")]
        sizes[arm] = {"file_bytes":file.stat().st_size, "text_bytes":text_size}
    return {"source":metadata["revision"], "measured":BLOCKS*len(CASES)*len(MODES)*len(ARMS),
            "warmups":len(CASES)*len(MODES)*len(ARMS), "sizes":sizes, "cells":result}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.write_text(json.dumps(summarize(args.work), indent=2)+"\n")
