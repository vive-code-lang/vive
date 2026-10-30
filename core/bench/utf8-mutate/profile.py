"""Count checked append and reserve work after preparing both real owning strings."""
from argparse import ArgumentParser
from pathlib import Path
import json
import os
import re
import subprocess
from check import HERE,run

def standard_cases():
    cases=[]
    for n in (32,4096,65536):
        for name,pre,start,stop in [('aligned',0,0,n),('unaligned',3,1,n-1),('opposite',7,2,n-3)]:
            for grow in (False,True):
                cap=pre if grow else pre+n
                cases.append((name+('-grow' if grow else '-reserved'),[n,cap,pre,start,stop,0,0]))
    for scalar in (65,0x7ff,0x800,0x10ffff):
        for cap in (7,16):
            cases.append((f'scalar-{scalar}-'+('grow' if cap==7 else 'reserved'),[32,cap,7,0,0,1,scalar]))
    cases += [('reserve-fits',[4096,4096,8,0,0,2,256]),('reserve-grows',[4096,8,8,0,0,2,4088])]
    return cases

def offset_cases():
    n=65536
    size=n-8
    return [(f'offset-{prefix}-{start}',[n,prefix+size,prefix,start,start+size,0,0])
            for prefix in range(8) for start in range(8)]

def profile(issuer,out,cases,source=None):
    out.mkdir();cc,rust=os.environ['CC'],os.environ['RUSTC']
    source=source or HERE/'measure.vive'
    unit=out/'unit.c'
    unit.write_text(run([issuer/'.lake/build/bin/nativeC','export',source,'measure_mutation','vive_mutation','--trust-foreign-module',source]).stdout)
    for label,file in [('unit',unit),('meter',HERE.parent/'utf8-owned-bytes/meter.c')]:
        run([cc,'-O3','-march=x86-64-v3','-std=c11','-I',issuer/'runtime','-c',file,'-o',out/(label+'.o')])
    run(['ar','rcs',out/'libappend.a',out/'unit.o',out/'meter.o'])
    exe=out/'run'
    run([rust,'--edition=2021','-C','opt-level=3','-C','target-cpu=x86-64-v3',HERE/'measure.rs','-L',out,'-l','static=append','-o',exe])
    rows=[]
    for label,args in cases:
        row=dict(case=label,args=args);outcomes=set()
        for arm in ('vive','rust'):
            name=f'{args[0]}-{label}-{arm}'
            raw=out/(name+'.callgrind')
            q=subprocess.run(['valgrind','--tool=callgrind','--instr-atstart=no','--callgrind-out-file='+str(raw),exe,arm,*map(str,args)],text=True,capture_output=True,check=True)
            (out/(name+'.stdout')).write_text(q.stdout);(out/(name+'.stderr')).write_text(q.stderr)
            row[arm]=int(re.search(r'^totals: (\d+)',raw.read_text(),re.M)[1]);outcomes.add(q.stdout.strip())
        assert len(outcomes)==1,(row,outcomes)
        row['frame']=outcomes.pop();rows.append(row)
    q=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).stdout.strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).stdout.strip(),
           rust=run([rust,'--version']).stdout.strip(),metric='Callgrind guest instructions for one append/reserve and public length/capacity reads; excludes input preparation, full-result copy and destruction',rows=rows)
    (out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(len(rows),q['source'])
if __name__=='__main__':
    options=ArgumentParser()
    options.add_argument('issuer',type=Path)
    options.add_argument('output',type=Path)
    options.add_argument('--alignments',action='store_true')
    args=options.parse_args()
    profile(args.issuer,args.output,offset_cases() if args.alignments else standard_cases())
