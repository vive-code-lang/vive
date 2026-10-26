import csv,json,statistics,sys
from collections import defaultdict
from itertools import permutations
from pathlib import Path
from importlib import import_module
root=Path("/tmp/xatu-heap-append-release")
out=root/"timing"
sys.path.insert(0,str(root/"current/core"))
oracle=import_module("bench.heap-append.measure").digest
events=[json.loads(l) for l in (root/"dispatch.jsonl").read_text().splitlines()]
assert events[-1]["event"]=="driver_exit" and events[-1]["status"]==0
processes={}
for e in events:
    if e['event']=='launch':
        assert e['pid'] not in processes
        processes[e['pid']]=e.copy()
    elif e['event']=='output':
        processes[e['pid']].update(stdout=e['stdout'],stderr=e['stderr'])
    elif e['event']=='exit':
        processes[e['pid']]['status']=e['status']
assert all(p['status']==0 for p in processes.values())
timed=[p for p in processes.values() if Path(p['argv'][0]).parent==out]
rows=list(csv.DictReader((out/"timings.tsv").open(),delimiter="\t"))
assert len(rows)==1536 and len(timed)==1664
assert all(p['child_affinity']==[30] and p['stderr']=='' for p in timed)
blocks=defaultdict(dict);order=defaultdict(list)
for row,p in zip(rows,timed[-len(rows):],strict=True):
    k=row['case'];n,m,b,c=map(int,(row['n'],row['mode'],row['block'],row['repeats']))
    arm=row['app'];base,nn,mm,cc=p['argv']
    assert Path(base).name==k+'-'+arm and (int(nn),int(mm),int(cc))==(n,m,c)
    digest,ns=map(int,p['stdout'].split())
    assert oracle(k,n,m)==int(row['digest']) and digest==(oracle(k,n,m)*c)%(1<<64) and ns==int(row['elapsed_ns'])
    blocks[k,n,m,b][arm]=ns;order[k,n,m,b].append(arm)
audits=list(csv.DictReader((out/"allocations.tsv").open(),delimiter="\t"))
assert len(audits)==64
for row in audits:
    k=row['case'];n=row['n'];m=row['mode'];arm=row['app']
    pid=next(p for p in processes.values() if p['argv']==list(map(str,[out/k/(k+'-'+arm+'-audit'),n,m,1])))
    h,ns=map(int,pid['stdout'].split());counts=list(map(int,pid['stderr'].split()))
    assert h==int(row['digest']) and counts==[int(row[t]) for t in ('malloc','calloc','initial_realloc','frees','resizes','size16')]
with (out/'ratios.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('case','n','mode','ratio','q1','median','q3'))
    for k,n,m in sorted({t[:3] for t in blocks}):
        assert {tuple(order[k,n,m,b]) for b in range(24)}==set(permutations(('vive','rust','cpp','composed')))
        for arm in ['composed','rust','cpp']:
            q=statistics.quantiles([blocks[k,n,m,b]['vive']/blocks[k,n,m,b][arm] for b in range(24)],method='inclusive')
            w.writerow((k,n,m,'vive/'+arm,*(f'{v:.6f}' for v in q)))
ns=[int(x['elapsed_ns']) for x in rows]
print(len(processes),'child launches;',len(rows),'timings;',len(audits),'audits;',len(blocks),'groups',min(ns)/1e6,max(ns)/1e6,'ms;',sum(v<100_000_000 for v in ns),'<100ms')
