import csv,json
from collections import Counter,defaultdict
from itertools import permutations,product
from statistics import quantiles,median
from release import root,kinds,arms,oracle
rows=list(csv.DictReader((root/"qualified-timings.tsv").open(),delimiter="\t"))
raw=[json.loads(s) for s in (root/"qualified-dispatch.jsonl").read_text().splitlines()]
timed=[r for r in raw if r["phase"]=="timed"]
assert len(raw)==3328 and len(rows)==len(timed)==3072
cells=defaultdict(dict);orders=defaultdict(list)
for row, r in zip(rows,timed,strict=True):
    for name in ("case","n","mode","position","arm","repeats","block"): assert str(r[name])==row[name]
    assert not r["stderr"] and not r["status"]
    h,elapsed=map(int,r["stdout"].split()); expected=oracle(r["case"],r["n"],r["mode"])
    assert int(row["digest"])==expected and h==expected*r["repeats"]%(1<<64) and elapsed==int(row["elapsed_ns"])
    k=(r["case"],r["n"],r["mode"],r["block"])
    cells[k][r["arm"]]=elapsed;orders[k].append(r["arm"])
with (root/"qualified-ratios.tsv").open("w") as f:
    w=csv.writer(f,delimiter="\t",lineterminator="\n");w.writerow(("case","n","mode","ratio","q1","median","q3"))
    for k,n,m in product(kinds,[4096,65536],range(4)):
        blocks=[cells[k,n,m,i] for i in range(24)]
        assert {tuple(orders[k,n,m,i]) for i in range(24)}==set(permutations(arms))
        for a,b in (("candidate","parent"),("candidate","rust"),("candidate","cpp"),("parent","rust")):
            q=quantiles([v[a]/v[b] for v in blocks],method="inclusive")
            w.writerow((k,n,m,f"{a}/{b}",*(f"{x:.6f}" for x in q)))
ns=[int(r["elapsed_ns"]) for r in rows]
print("timed, total, blocks, min_ms, max_ms, <100ms",len(rows),len(raw),len(cells),min(ns)/1e6,max(ns)/1e6,sum(v<100_000_000 for v in ns))
for k in kinds:
 for a in ('parent','rust'):
    q=[median(cells[k,65536,m,i]["candidate"]/cells[k,65536,m,i][a] for i in range(24)) for m in range(4)]
    print(k,"candidate/"+a,*[f"{v:.3f}" for v in q])
