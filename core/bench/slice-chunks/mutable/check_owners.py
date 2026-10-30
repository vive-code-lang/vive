"""Match each original mandatory owner's physical release against a Rust Drop observer."""
from itertools import product
from pathlib import Path
import json
import os
import sys

from check import HERE, MAX, run

def check(core,out):
    out.mkdir()
    src=HERE/'owners.vive';bins=core/'.lake/build/bin'
    checked=run([bins/'vive','check',src]).strip()
    (out/'unit.c').write_text(run([bins/'nativeC','export',src,'owner_chunks','vive_owner_chunks']))
    run([os.environ['RUSTC'],'--edition=2021','-O',HERE/'owners.rs','-o',out/'rust'])
    for name,flags in [('release',['-O3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        run([os.environ['CC'],*flags,'-std=c11','-I',out,'-I',core/'runtime',HERE/'owners.c','-o',out/name])
    cases=set()
    for n in (0,1,2,5,9,16):
        for width,kind,back,rest,halt in product({0,1,2,3,n,n+1,MAX},range(4),range(2),range(2),(1,2,MAX)):
            if kind<2 and rest:continue
            cases.add((n,width,kind,back,rest,halt,MAX))
        for width,kind,back,rest,halt in product({0,1,2,3,n,n+1},range(4,8),range(2),range(2),(1,2,MAX)):
            cases.add((n,width,kind,back,rest,halt,MAX))
    for n in (0,1,5,9):
        for width,kind,back,rest,halt in product((0,1,2,3,5,9,16),range(8,20),range(2),range(2),(1,2,MAX)):
            cases.add((n,width,kind,back,rest,halt,MAX))
    for n in (0,5,9):
        for denied,kind in product(range(n+3),range(20)):
            cases.add((n,3,kind,1,1,2,denied))
    cases=sorted(cases);wire=''.join(' '.join(map(str,row))+'\n' for row in cases)
    stock,release,fatal=(run([out/name],wire).splitlines() for name in ('rust','release','fatal'))
    originals=refused=references=0
    with (out/'histories.tsv').open('w') as log,(out/'reference.tsv').open('w') as ref:
        for i,(case,r,c,s) in enumerate(zip(cases,stock,release,fatal,strict=True)):
            assert r==c==s,(case,r,c,s)
            ok,value,attempts,*events=r.split()
            assert len(events)==len({e.split(':')[0] for e in events}), (case,events)
            originals+=len(events);refused+=ok=='0'
            print(*case,r,file=log)
            if i%103==0 or (case[-1]!=MAX and case[0]<9):
                deny=[] if case[-1]==MAX else ['--deny-allocation',str(case[-1])]
                record=json.loads(run([bins/'nativeC','reference',src,'owner_chunks',*map(str,case[:-1]),*deny,'--fuel','1500000']))
                assert record==dict(status='ok' if ok=='1' else 'err',result=int(value) if ok=='1' else None),(case,record)
                print(*case,json.dumps(record),file=ref);references+=1
    report=dict(cases=len(cases),original_releases=originals,physical_setup_refusals=refused,reference=references,
                checked=checked,issuer=run(['git','-C',core,'rev-parse','HEAD']).strip(),source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),rust=run([os.environ['RUSTC'],'--version']).strip())
    (out/'qualification.json').write_text(json.dumps(report,indent=2)+'\n');print(report)

if __name__=='__main__':
    check(*map(Path,sys.argv[1:]))
