from collections import defaultdict, Counter
import csv
from itertools import permutations
import json
from pathlib import Path
from statistics import quantiles
from build_screen import root
from time_screen import arms

rows=list(csv.DictReader((root/"timings.tsv").open(),delimiter="\t"))
if len(rows)!=1344: raise SystemExit("timings pending")
raw=[json.loads(s) for s in (root/"screen-dispatch.jsonl").read_text().splitlines()]
timed=[r for r in raw if r["phase"]=="timed"]
blocks=defaultdict(dict); orders=defaultdict(list)
assert len(timed)==len(rows) and len(raw)==1456
for row,r in zip(rows,timed,strict=True):
    for name in ("case","mode","block","position","arm","repeats","n"):
        assert str(r[name])==row[name]
    h, ns=map(int,r["stdout"].split()); assert r["status"]==0 and not r["stderr"] and r["argv"][-1]==row["repeats"]
    assert ns==int(row["elapsed_ns"]) and h==int(row["digest"])*int(row["repeats"])%(1<<64)
    k=(row["case"],int(row["mode"]),int(row["block"]))
    blocks[k][row["arm"]]=ns;orders[k].append(row["arm"])
with (root/"ratios.tsv").open("w") as f:
    w=csv.writer(f,delimiter="\t",lineterminator="\n")
    w.writerow(("case","mode","ratio","q1","median","q3"))
    for k,m in sorted(set(t[:2] for t in blocks)):
        p=Counter(tuple(orders[k,m,i]) for i in range(24))
        assert set(p)==set(permutations(arms[k])) and len(set(p.values()))==1
        for a,b in [("run","checked"),("run","rust"),("checked","rust")]+([("target","checked")] if "target" in arms[k] else []):
            q=quantiles([blocks[k,m,i][a]/blocks[k,m,i][b] for i in range(24)],method="inclusive")
            w.writerow((k,m,f"{a}/{b}",*(f"{v:.6f}" for v in q)))
ns=[int(r["elapsed_ns"]) for r in rows]
print("timed, dispatch, complete blocks, min_ms, max_ms, k<100ms:",len(rows),len(raw),len(blocks),min(ns)/1e6,max(ns)/1e6,sum(t<100_000_000 for t in ns))
