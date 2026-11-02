from collections import defaultdict,deque
from itertools import product
from math import ceil
from pathlib import Path
from statistics import median,quantiles
import csv,json,os,random,resource,subprocess as sp,sys,time
phase,pdt=map(Path,sys.argv[1:3]);cpu,sib=map(int,sys.argv[3:5]);out=phase/'samples';out.mkdir()
assert os.sched_getaffinity(0)=={cpu}
bindings=json.loads((pdt/'products.json').read_bytes());exes=bindings['executables']
cases=[tuple(c) for c in bindings['cases']];orders=[('selected','other'),('other','selected')]*int(os.environ.get('VIVE_RANK_ORDER_CYCLES', '4'))
seed=296431;target=int(os.environ.get('VIVE_RANK_TARGET_NS', '160000000'));pilot_reps=8
(out/'protocol.json').write_text(json.dumps(dict(cases=cases,orders=orders,seed=seed,target_fastest_timed_region_ns=target,pilot_repeats=pilot_reps,cpu=cpu,sibling=sib,source_original=bindings['original'],source_selected=bindings['selected'],issuer=bindings['issuer'],rust=bindings['rust'],inputs=bindings['inputs'],operation=bindings['operation'],accept='Both children must have >=0.98 whole CPU/wall and >=0.98 timed region CPU/wall, with zero sibling busy ticks.'),indent=2)+'\n')
def busy():
    values=list(map(int,next(l.split()[1:]for l in Path('/proc/stat').read_text().splitlines() if l.startswith(f'cpu{sib} '))))
    return sum(values[i]for i in (0,1,2,5,6,7))
def child_cpu():
    ru=resource.getrusage(resource.RUSAGE_CHILDREN);return ru.ru_utime+ru.ru_stime
def subject(case,arm,reps,stage,raw,block=None):
    kind,shape,other,layout=case;role='selected' if arm=='selected' else other
    args=[exes[kind+'/'+role+'/'+layout],str(pdt/(shape+'.input')),str(pdt/(kind+'-'+shape+'-'+role+'.expected')),str(reps)]
    ticks,start_cpu=busy(),child_cpu();utc=time.time_ns();start=time.monotonic_ns()
    child=sp.Popen(args,stdout=sp.PIPE,stderr=sp.PIPE,text=True);mask=sorted(os.sched_getaffinity(child.pid));stdout,stderr=child.communicate()
    wall=time.monotonic_ns()-start;cpu_ratio=(child_cpu()-start_cpu)*1e9/wall;sibling_ticks=busy()-ticks
    assert child.returncode==0 and mask==[cpu] and not stderr,(child.returncode,mask,stderr)
    count,frame_bytes,elapsed,region_cpu=map(int,stdout.split());assert count==reps and frame_bytes==bindings['bytes'][kind+'/'+shape] and elapsed>0 and region_cpu>0
    row=dict(case=case,arm=arm,role=role,block=block,phase=stage,pid=child.pid,start_utc_ns=utc,end_utc_ns=time.time_ns(),argv=args,affinity=mask,stdout=stdout,stderr=stderr,status=child.returncode,wall_ns=wall,repeats=reps,cpu_wall=cpu_ratio,sibling_ticks=sibling_ticks,elapsed_ns=elapsed,timed_cpu_ns=region_cpu,timed_cpu_wall=region_cpu/elapsed)
    print(json.dumps(row),file=raw,flush=True);return row
def schedule():
    q=[(c,i,o) for c in cases for i,o in enumerate(orders)];random.Random(seed).shuffle(q);return deque(q)
def accepted(pair):return all(r['cpu_wall']>=.98 and r['timed_cpu_wall']>=.98 and r['sibling_ticks']==0 for r in pair)
with (out/'subjects.jsonl').open('x')as raw,(out/'groups.jsonl').open('x')as tape:
    counts={}
    for c in cases:
        pilots=[subject(c,arm,pilot_reps,'pilot',raw)for arm in orders[0]]
        counts[c]=max(1,ceil(target*pilot_reps/min(r['elapsed_ns']for r in pilots)))
    todo=schedule()
    while todo:
        c,i,order=todo.popleft();prev=busy()
        while True:
            time.sleep(.075);now=busy()
            if prev==now:break
            prev=now
        pair=[subject(c,arm,counts[c],'full',raw,i)for arm in order];ok=accepted(pair)
        print(json.dumps(dict(case=c,block=i,order=order,accepted=ok,processes=[[r['pid'],r['start_utc_ns']]for r in pair])),file=tape,flush=True)
        if not ok:todo.append((c,i,order))
raw=[json.loads(x)for x in (out/'subjects.jsonl').read_text().splitlines()];groups=[json.loads(x)for x in (out/'groups.jsonl').read_text().splitlines()]
bykey={(r['pid'],r['start_utc_ns']):r for r in raw};assert len(bykey)==len(raw);todo=schedule();used=set();panels=defaultdict(dict);admit=[]
for g in groups:
    c,i,order=todo.popleft();assert tuple(g['case'])==c and g['block']==i and tuple(g['order'])==order
    ids=[tuple(x)for x in g['processes']];pair=[bykey[x]for x in ids];assert not used.intersection(ids);used.update(ids)
    for arm,r in zip(order,pair):assert r['arm']==arm and r['phase']=='full' and r['block']==i and tuple(r['case'])==c and r['repeats']==counts[c]
    assert g['accepted']==accepted(pair)
    if not g['accepted']:todo.append((c,i,order));continue
    assert i not in panels[c];panels[c][i]={r['arm']:r['elapsed_ns']/r['repeats'] for r in pair};admit.extend(pair)
assert not todo and used=={k for k,r in bykey.items()if r['phase']=='full'}
with (out/'paired.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['kind','shape','comparator','layout','pairs','calls_per_child','candidate_ns','comparator_ns','q25_ratio','median_ratio','q75_ratio'])
    for c in cases:
        data=panels[c];assert set(data)==set(range(len(orders)));pairs=list(data.values());ratios=[r['selected']/r['other'] for r in pairs]
        q25,mid,q75=quantiles(ratios,n=4,method='inclusive')
        w.writerow([*c,len(pairs),counts[c],round(median(r['selected']for r in pairs)),round(median(r['other']for r in pairs)),q25,mid,q75])
facts=dict(cells=len(cases),pilots=sum(r['phase']=='pilot'for r in raw),subjects=len(raw),attempts=len(groups),admitted=len(admit)//2,min_cpu_wall=min(r['cpu_wall']for r in admit),min_region_cpu_wall=min(r['timed_cpu_wall']for r in admit),max_sibling_ticks=max(r['sibling_ticks']for r in admit))
(out/'qualification.json').write_text(json.dumps(facts,indent=2)+'\n');print(facts)
