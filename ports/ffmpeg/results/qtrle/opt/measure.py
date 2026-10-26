"""Compare already-qualified registered QTRLE binaries on identical packet traces."""
import argparse
from datetime import datetime, timezone
from itertools import permutations
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import time

def dist(seq):
    q=statistics.quantiles(seq,n=4,method='inclusive')
    return [q[0],statistics.median(seq),q[2]]

def frames_for(case,hold):
    name=case['profile']
    if name=='duplicate': return 8192
    if name=='delta':
        if hold: return 128 if case['width']==640 else 2048
        return 8192
    return max(32,16*1024*1024//(case['width']*case['height']*3))

def run(profiles,qual,trace_dir,seed):
    rng=random.Random(seed)
    orders=list(permutations(profiles));rng.shuffle(orders)
    cells=[dict(profile=case['profile'],width=case['width'],height=case['height'],
                hold_previous=hold,loops=(frames_for(case,hold)+case['packets_per_cycle']-1)//case['packets_per_cycle'],
                packets_per_cycle=case['packets_per_cycle'],rounds=[]) for case in qual['traces'] for hold in (False,True)]
    start=datetime.now(timezone.utc).isoformat();wall=time.monotonic();decoded=0
    for i in range(len(orders)):
        schedule=list(range(len(cells)));rng.shuffle(schedule)
        for j,idx in enumerate(schedule):
            cell=cells[idx];order=orders[(i+idx)%len(orders)]
            trace=trace_dir/f"{cell['profile']}-{cell['width']}.trace"
            frames=cell['loops']*cell['packets_per_cycle']
            row={'round':i,'cell_order':j,'order':list(order),'elapsed_ns':{}}
            for name in order:
                out=subprocess.check_output([profiles[name],trace,str(int(cell['hold_previous'])),str(cell['loops']),'time','-'])
                ns,n,s=map(int,out.split())
                assert ns>0 and n==frames and cell.setdefault('result_sum',s)==s
                row['elapsed_ns'][name]=ns;decoded+=n
            cell['rounds'].append(row)
        print('round',i+1,'of',len(orders),flush=True)
    elapsed=time.monotonic()-wall
    for cell in cells:
        frames=cell['loops']*cell['packets_per_cycle']
        cell['frames_per_observation']=frames
        rows=cell['rounds']
        cell['ns_per_frame_q1_median_q3']={
            name:dist([r['elapsed_ns'][name]/frames for r in rows]) for name in profiles}
        cell['paired_ratio_q1_median_q3']={a+'/'+b:dist([r['elapsed_ns'][a]/r['elapsed_ns'][b] for r in rows])
            for a in profiles for b in ('stock','baseline') if a!=b}
    return {'upstream_revision':qual['upstream_revision'],'compiler':subprocess.check_output([os.environ.get('CC','cc'),'--version'],text=True).splitlines()[0],
            'host':platform.system()+' '+platform.machine(),'cpu':subprocess.check_output(['sysctl','-n','machdep.cpu.brand_string'],text=True).strip() if platform.system()=='Darwin' else next((line.split(':',1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')),platform.processor()),
            'method':'One AVCodec thread. Each variant executes once per shape and block. Each shape sees every order permutation. Shape order is shuffled each block; both the shape position and execution order are saved. Each process loads and warms the same trace before timing. Ratios divide elapsed times within a block. Quartiles use linear interpolation (inclusive).',
            'seed':seed,'start_utc':start,'wall_seconds':elapsed,'frame_decodes':decoded,'variants':list(profiles),'observations':cells}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--qualified',type=Path,required=True);p.add_argument('--traces',type=Path,required=True)
    p.add_argument('--binary',nargs=2,action='append',metavar=('NAME','FILE'),required=True)
    p.add_argument('--report',type=Path,required=True);p.add_argument('--seed',type=int,default=2400811)
    a=p.parse_args();profiles={name:Path(path).resolve() for name,path in a.binary}
    assert 'stock' in profiles and 'baseline' in profiles
    info=run(profiles,json.loads(a.qualified.read_text()),a.traces.resolve(),a.seed)
    info['end_utc']=datetime.now(timezone.utc).isoformat()
    if hasattr(os,'sched_getaffinity'):
        info['cpu_affinity']=sorted(os.sched_getaffinity(0))
    a.report.write_text(json.dumps(info,separators=(',',':'))+'\n')
    print('wall seconds',info['wall_seconds'],'frames',info['frame_decodes'])
