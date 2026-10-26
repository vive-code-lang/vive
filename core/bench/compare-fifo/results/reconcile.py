import csv,json,statistics,sys
from collections import defaultdict
from itertools import permutations
from pathlib import Path
from importlib import import_module
root=Path('/tmp/xatu-fifo-release');out=root/'timing'
sys.path.insert(0,str(root/'current/core'))
ben=import_module('bench.compare-fifo.measure');oracle=ben.digest

def records(path):
    with path.open() as f: ev=[json.loads(l) for l in f]
    assert ev[-1]['event']=='driver_exit' and ev[-1]['status']==0
    ps={}
    for e in ev:
        if e['event']=='launch': ps[e['pid']]=e.copy()
        elif e['event']=='output': ps[e['pid']].update(stdout=e['stdout'],stderr=e['stderr'])
        elif e['event']=='exit': ps[e['pid']]['status']=e['status']
    assert all(p['status']==0 for p in ps.values())
    return list(ps.values())
prep=records(root/'prepare-dispatch.jsonl')
timed=records(root/'dispatch.jsonl')
traces=records(root/'capacity-dispatch.jsonl')
rows=list(csv.DictReader((out/'timings.tsv').open(),delimiter='\t'))
assert len(timed)==1664 and len(rows)==1536
blocks=defaultdict(dict);orders=defaultdict(list)
for row,p in zip(rows,timed[-len(rows):],strict=True):
    assert p['child_affinity']==[30] and p['stderr']==''
    k=row['case'];n,m,b,c=map(int,(row['n'],row['mode'],row['block'],row['repeats']))
    app=row['app'];base,nn,mm,cc=p['argv'];assert Path(base)==out/(k+'-'+app) and (int(nn),int(mm),int(cc))==(n,m,c)
    h,ns=map(int,p['stdout'].split());assert int(row['digest'])==oracle(k,n,m) and h==oracle(k,n,m)*c%(1<<64) and ns==int(row['elapsed_ns'])
    blocks[k,n,m,b][app]=ns;orders[k,n,m,b].append(app)
alloc=list(csv.DictReader((out/'allocations.tsv').open(),delimiter='\t'))
for r in alloc:
    argv=list(map(str,[out/r['case']/(r['case']+'-'+r['app']+'-audit'),r['n'],r['mode'],1]))
    p=next(p for p in prep if p['argv']==argv)
    assert int(p['stdout'].split()[0])==int(r['digest'])
    assert list(map(int,p['stderr'].split()))==[int(r[t]) for t in ('malloc','calloc','initial_realloc','frees','resizes','size16')]
caps=list(csv.DictReader((root/'capacity/capacities.tsv').open(),delimiter='\t'))
for r in caps:
    argv=list(map(str,[root/'capacity'/(r['case']+'-'+r['arm']),r['n'],r['mode']]))
    p=next(p for p in traces if p['argv']==argv);h,*v=map(int,p['stdout'].split())
    assert h==oracle(r['case'],int(r['n']),int(r['mode']))
    assert v==[int(r[t]) for t in ('front_or_ring_capacity','back_capacity','live_at_close','refills','relocated','owners_released')]
with (out/'ratios.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('case','n','mode','ratio','q1','median','q3'))
    for k,n,m in sorted({t[:3] for t in blocks}):
        assert {tuple(orders[k,n,m,b]) for b in range(24)}==set(permutations(('vive','rust','cpp','ring')))
        for x,y in [('vive','ring'),('vive','rust'),('vive','cpp'),('ring','rust')]:
            q=statistics.quantiles([blocks[k,n,m,b][x]/blocks[k,n,m,b][y] for b in range(24)],method='inclusive')
            w.writerow((k,n,m,x+'/'+y,*(f'{a:.6f}' for a in q)))
ns=[int(x['elapsed_ns']) for x in rows]
print(len(prep),'qualification processes,',len(timed),'timing-phase processes,',len(traces),'capacity processes,',len(rows),'timed,',len(alloc),'allocator rows,',len(caps),'capacity rows,',len(blocks),'complete groups,',min(ns)/1e6,max(ns)/1e6,'ms,',sum(n<100_000_000 for n in ns),'<100ms')
