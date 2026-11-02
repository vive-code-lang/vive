"""Measure three node-search substitutions against the byte-identical binary baseline."""
import argparse
import itertools
import json
import math
import os
from pathlib import Path
import random
import re
import statistics
import subprocess
import time

from measure import CASES, CORE, HERE, MASK, expected

ARMS=('binary','exact','linear','edge')
CELLS=[c for c in CASES if c[2]]
LIB='b2835dd536cf87c7e845f5170850ba7d2c7b71bd'
FIXTURE='0c78586f10b3c636b7f534a6e3b9a2b1fc48e61e'


def substitute(source,arm):
    if arm=='binary':return source
    begin=source.index('  set lo 0',source.index('proc btree_bound<'))
    end=source.index('choose:\n',begin)
    if arm=='exact':
        region=source[begin:end].replace('  eq reverse 0 -> after before\nunequal:',
            '  set lo mid\n  eq reverse 0 -> skip_after choose\nskip_after:\n  add lo lo 1\n  jump choose\nunequal:')
    else:
        region=(HERE/'search'/f'{arm}.txt').read_text()
    return source[:begin]+region+source[end:]


def prepare(out,original,compiler,run):
    cc=os.getenv('CC','gcc-13');flags=['-O3','-std=c11','-march=x86-64-v3','-I',CORE/'runtime']
    paths=['std/btree.vive','std/btree_set.vive','std/key_value.vive','std/word_ranges.vive',
           'bench/btree-bounds/bounds.vive','bench/borrowed_lookup/inputs.vive','bench/ordered/order.vive']
    sources={p:run(['git','-C',CORE,'show',f'{LIB if p.startswith("std/") else FIXTURE}:core/{p}']) for p in paths}
    compiler_env=dict(source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),library=LIB,fixture=FIXTURE,
                      compiler=str(compiler),cc=run([cc,'--version']).splitlines()[0],original=str(original),
                      flags=list(map(str,flags)))
    (out/'environment.json').write_text(json.dumps(compiler_env,indent=2)+'\n')
    with (out/'counts.tsv').open('x') as counts:
        print('arm\tn\tmixed\tpasses\tnodes\tcomparisons\tdigest',file=counts)
        for arm in ARMS:
            d=out/arm;d.mkdir()
            for p,src in sources.items():
                path=d/p;path.parent.mkdir(parents=True,exist_ok=True)
                path.write_text(substitute(src,arm) if p=='std/btree.vive' else src)
            path=d/'bench/btree-bounds/bounds.vive'
            source=run([compiler,'export',path,'bound_sweep','vive_bound_sweep'])
            (d/'shared.c').write_text(source)
            run([cc,*flags,'-c',d/'shared.c','-o',d/'shared.o'])
            run([cc,original/'clock.o',d/'shared.o','-pthread','-ldl','-lm','-o',d/'run'])
            if arm=='binary':
                run(['cmp',original/'shared.o',d/'shared.o'])
                run(['cmp',original/'shared',d/'run'])
            lines=run(['lake','env','lean','--run',HERE/'Workers.lean',path],cwd=CORE)
            ids={name:(int(func),int(head)) for name,func,head in (line.split() for line in lines.splitlines())}
            probe,_=ids['tree_probe_ref'];bound,head=ids['btree_bound']
            counted,n=re.subn(rf'(?m)^(static inline [^\n]+ vv_p_{probe}\([^\n]+\) \{{)$',r'\1\n  ++probes;',source)
            assert n==1
            match=re.search(rf'(?m)^static inline [^\n]+ vv_p_{bound}\([^\n]+\) \{{$',counted)
            start=match.end()
            stop=counted.index('\n}\n',start)
            body=counted[start:stop]
            tag=f'\nL{head}: '
            assert body.count(tag)==1
            counted=counted[:start]+body.replace(tag,tag+'++nodes; ')+counted[stop:]
            (d/'counted.c').write_text('#include <stdint.h>\nuint64_t probes,nodes;\n'+counted)
            run([cc,*flags,d/'counted.c',HERE/'search/count.c','-o',d/'count'])
            for case in CASES:
                h,nodes,probes=map(int,run([d/'count',*case],stage='count',arm=arm,case=case).split())
                assert h==expected(*case) and ((nodes>0 and probes>0) if case[2] else nodes==probes==0)
                print(arm,*case,nodes,probes,h,sep='\t',file=counts)
                values=run([d/'run',*case,1,0],stage='smoke',arm=arm,case=case)
                assert int(values.split()[1])==h


def main(args):
    out=args.out.resolve();original=args.original.resolve()
    if args.cpu is None:out.mkdir()
    else:os.sched_setaffinity(0,{args.cpu})
    with (out/('build.jsonl' if args.cpu is None else 'time.jsonl')).open('x') as journal:
        def run(argv,cwd=None,**meta):
            argv=list(map(str,argv));begin=time.time_ns()
            child=subprocess.Popen(argv,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
            mask=sorted(os.sched_getaffinity(child.pid));stdout,stderr=child.communicate()
            print(json.dumps(dict(argv=argv,pid=child.pid,affinity=mask,start_ns=begin,end_ns=time.time_ns(),
                                  status=child.returncode,stdout=stdout,stderr=stderr,**meta)),file=journal,flush=True)
            if child.returncode:raise RuntimeError((argv,stdout[-500:],stderr))
            return stdout
        if args.cpu is None:
            prepare(out,original,args.compiler.resolve(),run)
            return
        def sample(arm,case,reps,stage,block=None,pos=None):
            ns,h=map(int,run([out/arm/'run',*case,reps,0],arm=arm,case=case,reps=reps,stage=stage,
                             block=block,position=pos).split())
            assert h==expected(*case)*reps&MASK
            return ns
        counts={}
        for case in CELLS:
            probe=min(sample(a,case,1,'pilot',0) for a in ARMS)
            reps=max(1,math.ceil(60e6/probe))
            steady=min(sample(a,case,reps,'pilot',1) for a in reversed(ARMS))
            counts[case]=max(1,math.ceil(225e6/probe),math.ceil(225e6*reps/steady))
        with (original/'time.jsonl').open() as prev:
            for row in map(json.loads,prev):
                c=tuple(row['case'])
                if row['stage']=='full' and c in counts and row['arm']=='shared':
                    counts[c]=max(counts[c],math.ceil(225e6*row['reps']/int(row['stdout'].split()[0])))
        orders=[tuple(ARMS[i] for i in row) for row in
                ((0,1,3,2),(1,2,0,3),(2,3,1,0),(3,0,2,1))]*2
        schedule=list(itertools.product(CELLS,enumerate(orders)))
        random.Random(11011).shuffle(schedule);results={}
        for case,(b,order) in schedule:
            for pos,arm in enumerate(order):
                results[case,b,arm]=sample(arm,case,counts[case],'full',b,pos)
        with (out/'ratios.tsv').open('x') as f:
            print('n\tmixed\tpasses\tarm\tns_per_lifecycle\tq25\tmedian_vs_binary\tq75',file=f)
            for c in CELLS:
                for arm in ARMS:
                    ns=statistics.median(results[c,b,arm]/counts[c] for b in range(8))
                    rat=[results[c,b,arm]/results[c,b,'binary'] for b in range(8)]
                    q=statistics.quantiles(rat,n=4,method='inclusive')
                    print(*c,arm,f'{ns:.2f}',*[f'{v:.5f}' for v in q],sep='\t',file=f)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('out','original','compiler'):p.add_argument('--'+k,type=Path,required=True)
    p.add_argument('--cpu',type=int)
    main(p.parse_args())
