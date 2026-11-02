"""Time checked word drains on fresh deques, using a common call count in each paired cell."""
from collections import defaultdict,deque
from functools import cache
from itertools import product
from math import ceil
from pathlib import Path
from statistics import median,quantiles
import csv
import json
import os
import random
import resource
import subprocess as sp
import sys
import time

phase=Path(sys.argv[1]).resolve()
cpu=int(sys.argv[2])
assert sorted(os.sched_getaffinity(0))==[cpu]
siblings=list(map(int,Path(f'/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list').read_text().strip().replace('-',',').split(',')))
sibling,=set(siblings)-{cpu}
products=Path(sys.argv[3]).resolve()
exes=json.load(open(products/'subjects.json'))
config=json.loads((products/'clock-config.json').read_text()) if (products/'clock-config.json').exists() else {'baselines':['sparse','rust','clang'],'layouts':['clock-first','kernel-first']}
candidate=config.get('candidate','dense')
labels=config.get('labels',['prefix','near-front','partial-alternating','whole'])
stage=config.get('stage','fresh-dense-drain')
out=phase/config.get('samples','samples');out.mkdir()
cases=list(product(config['baselines'],(65536,),range(len(labels)),config['layouts']))
orders=((candidate,'other'),('other',candidate))*4
seed=config.get('seed',809956); pilot_repeats=64; target=175_000_000
(out/'protocol.json').write_text(json.dumps(dict(cpu=cpu,sibling=sibling,seed=seed,cases=cases,orders=orders,
    pilot_calls=pilot_repeats,target_child_wall_ns=target,calibration='same calls in both arms sized by faster pilot whole-child wall',
    region=config.get('region','one range drain per fresh word ring. Construction and final survivor fold are outside the operation clock')),indent=2)+'\n')
(out/'bindings.json').write_bytes((products/'bindings.json').read_bytes())

def busy():
    raw=next(l.split()[1:] for l in Path('/proc/stat').read_text().splitlines() if l.split()[0]==f'cpu{sibling}')
    values=list(map(int,raw));return sum(values[i] for i in (0,1,2,5,6,7))
def child_cpu():
    usage=resource.getrusage(resource.RUSAGE_CHILDREN);return usage.ru_utime+usage.ru_stime
gold=json.loads((products/'digests.json').read_text())
def digest(n,mode):
    return gold[str(mode)]
def subject(raw,case,arm,reps,stage,block=None):
    other,n,mode,layout=case;role=arm if arm==candidate else other
    argv=[exes[role+'/'+layout],str(n),str(mode),str(reps)]
    ticks,used=busy(),child_cpu();utc=time.time_ns();start=time.monotonic_ns()
    child=sp.Popen(argv,stdout=sp.PIPE,stderr=sp.PIPE,text=True)
    affinity=sorted(os.sched_getaffinity(child.pid))
    stdout,stderr=child.communicate()
    wall=time.monotonic_ns()-start;end=time.time_ns();ratio=(child_cpu()-used)*1e9/wall
    value,elapsed=map(int,stdout.split())
    row=dict(case=case,arm=arm,role=role,phase=stage,block=block,repeats=reps,pid=child.pid,argv=argv,affinity=affinity,
             status=child.returncode,start_utc_ns=utc,end_utc_ns=end,wall_ns=wall,cpu_wall=ratio,
             sibling_ticks=busy()-ticks,elapsed_ns=elapsed,stdout=stdout,stderr=stderr)
    print(json.dumps(row),file=raw,flush=True)
    assert child.returncode==0 and not stderr and affinity==[cpu] and value==digest(n,mode)*reps%2**64 and elapsed>0
    return row

def schedule():
    jobs=[(case,block,order) for case in cases for block,order in enumerate(orders)]
    random.Random(seed).shuffle(jobs);return deque(jobs)
def accepted(rows):
    return all(r['cpu_wall']>=.98 and r['sibling_ticks']==0 for r in rows)
def record():
    with (out/'subjects.jsonl').open('x') as raw,(out/'groups.jsonl').open('x') as groups:
        counts={}
        for case in cases:
            pilot=[subject(raw,case,arm,pilot_repeats,'pilot') for arm in orders[0]]
            counts[case]=max(1,ceil(target*pilot_repeats/min(r['wall_ns'] for r in pilot)))
        queue=schedule()
        while queue:
            case,block,order=queue.popleft();prev=busy()
            while True:
                time.sleep(.075);now=busy()
                if prev==now:break
                prev=now
            rows=[subject(raw,case,arm,counts[case],'full',block) for arm in order]
            ok=accepted(rows)
            print(json.dumps(dict(case=case,block=block,order=order,accepted=ok,
                         processes=[[r['pid'],r['start_utc_ns']] for r in rows])),file=groups,flush=True)
            if not ok:queue.append((case,block,order))
def replay():
    raw=[json.loads(s) for s in (out/'subjects.jsonl').read_text().splitlines()]
    groups=[json.loads(s) for s in (out/'groups.jsonl').read_text().splitlines()]
    by_id={(r['pid'],r['start_utc_ns']):r for r in raw};assert len(by_id)==len(raw)
    pilots=defaultdict(dict)
    for row in raw:
        case=tuple(row['case']);other,n,mode,layout=case
        assert row['status']==0 and row['affinity']==[cpu] and not row['stderr']
        result,ns=map(int,row['stdout'].split())
        assert result==digest(n,mode)*row['repeats']%2**64 and ns==row['elapsed_ns']>0
        if row['phase']=='pilot':
            assert row['repeats']==pilot_repeats and row['arm'] not in pilots[case]
            pilots[case][row['arm']]=row
    counts={}
    for c in cases:
        assert set(pilots[c])==set(orders[0]);counts[c]=ceil(target*pilot_repeats/min(x['wall_ns'] for x in pilots[c].values()))
    remaining=schedule();admitted=defaultdict(dict);used=set();admitted_rows=[]
    for g in groups:
        case,block,order=remaining.popleft()
        assert (tuple(g['case']),g['block'],tuple(g['order']))==(case,block,order)
        ids=list(map(tuple,g['processes']));pair=[by_id[k] for k in ids]
        assert all(k not in used for k in ids);used.update(ids)
        assert all(r['phase']=='full' and tuple(r['case'])==case and r['arm']==arm and r['block']==block and
                   r['repeats']==counts[case] for r,arm in zip(pair,order,strict=True))
        assert g['accepted']==accepted(pair)
        if not g['accepted']:
            remaining.append((case,block,order));continue
        assert block not in admitted[case]
        admitted[case][block]={r['arm']:r['elapsed_ns']/r['repeats'] for r in pair}
        admitted_rows.extend(pair)
    assert not remaining and used=={k for k,r in by_id.items() if r['phase']=='full'}
    with (out/'paired.tsv').open('w') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('other','n','operation','layout','pairs','calls_per_child',candidate+'_ns','other_ns','q25','paired_median','q75'))
        for case in cases:
            cells=admitted[case];assert set(cells)==set(range(8))
            pairs=list(cells.values());ratios=[v[candidate]/v['other'] for v in pairs]
            q25,center,q75=quantiles(ratios,n=4,method='inclusive')
            other,n,mode,layout=case
            w.writerow((other,n,labels[mode],layout,len(pairs),counts[case],
                        round(median(v[candidate] for v in pairs)),round(median(v['other'] for v in pairs)),q25,center,q75))
    facts=dict(cells=len(cases),pilots=sum(map(len,pilots.values())),subjects=len(raw),attempts=len(groups),
               admitted=len(admitted_rows)//2,min_cpu_wall=min(r['cpu_wall'] for r in admitted_rows),
               max_sibling_ticks=max(r['sibling_ticks'] for r in admitted_rows))
    (out/'qualification.json').write_text(json.dumps(facts,indent=2)+'\n');print(facts)
try:
    record();replay()
finally:
    raw=out/'subjects.jsonl'
    if raw.exists():
        with (phase/stage/'children.jsonl').open('w') as f:
            for row in map(json.loads,raw.read_text().splitlines()):
                print(json.dumps({k:row[k] for k in ('pid','argv','status','affinity','phase','start_utc_ns','end_utc_ns')}),file=f)
