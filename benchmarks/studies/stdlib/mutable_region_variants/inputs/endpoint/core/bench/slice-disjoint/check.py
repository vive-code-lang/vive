"""Compare paired interval borrowing, visit order, interrupted edits and original releases with Rust."""
from itertools import product
from pathlib import Path
import json
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MAX = (1 << 64) - 1


def run(args, wire=None):
    job = subprocess.run(args, input=wire, text=True, capture_output=True)
    if job.returncode:
        raise RuntimeError((list(map(str,args)),job.stdout[-300:],job.stderr[-1500:]))
    return job.stdout


def histories():
    cases = set()
    for n in (0, 1, 3, 7):
        windows = {(0,n),(n,n),(n+1,n),(0,n+1),(MAX,MAX)}
        if n >= 3:
            windows.add((1,n-1))
        for first,end in windows:
            size = end-first if first <= end <= n else n
            cuts = sorted({0,1,size//2,size,size+1,MAX})
            spans = {(x,y) for x,y in product(cuts,repeat=2) if x == y or x == 0 or y == size}
            for (a,b),(c,d) in product(sorted(spans),repeat=2):
                for kind in (0,1):
                    cases.add((n,first,end,a,b,c,d,kind,MAX,MAX))
            for a,c in product(cuts,repeat=2):
                cases.add((n,first,end,a,a,c,c,2,MAX,MAX))
            for kind,halt in product((4,5),(1,2,MAX)):
                cases.add((n,first,end,0,0,0,0,kind,halt,MAX))
        for kind,denial in product((4,5),range(n+3)):
            cases.add((n,0,n,0,0,0,0,kind,MAX,denial))
        for a,b,c,d in [(0,1,2,3),(2,3,0,1),(0,2,2,2),(1,1,0,3),(0,0,0,0),(n,n,n,n)]:
            for kind,halt in product(range(4),(1,2,MAX)):
                cases.add((n,0,n,a,b,c,d,kind,halt,MAX))
        for kind,denial in product(range(4),range(n+3)):
            cases.add((n,0,n,0,1,2,3,kind,MAX,denial))
    return sorted(cases)


def qualify(issuer,out):
    out.mkdir()
    bins = issuer/'.lake/build/bin'
    src = HERE/'owners.vive'
    checked = run([bins/'vive','check',src]).strip()
    (out/'unit.c').write_text(run([bins/'nativeC','export',src,'range_case','vive_range_case']))
    rust = run([os.environ['RUSTC'],'--version']).strip()
    assert rust.startswith('rustc 1.88.0 ')
    run([os.environ['RUSTC'],'--edition=2021','-O',HERE/'stock.rs','-o',out/'rust'])
    for name,flags in [('release',['-O3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        run([os.environ['CC'],*flags,'-std=c11','-I',issuer/'runtime','-I',out,HERE/'native.c','-o',out/name])
    cases = histories()
    wire = ''.join(' '.join(map(str,case))+'\n' for case in cases)
    runs = [run([out/name],wire).splitlines() for name in ('rust','release','fatal')]
    released = setups = accepted = interrupted = invalid = refs = 0
    with (out/'histories.tsv').open('w') as tape, (out/'reference.tsv').open('w') as ref:
        for i,(case,stock,native,fatal) in enumerate(zip(cases,*runs,strict=True)):
            assert stock == native == fatal, (case,stock,native,fatal)
            ok,code,_attempts,*events=stock.split()
            assert len(events)==len({x.split(':')[0] for x in events})
            released+=len(events)
            setups+=ok=='0'
            accepted+=ok=='1' and int(code)%4==1
            interrupted+=ok=='1' and int(code)%4==2 and int(code)//4>0
            invalid+=ok=='1' and int(code)==2
            print(*case,stock,file=tape)
            if i%139 == 0 or (case[-1] != MAX and case[0] <= 3):
                flags=[] if case[-1]==MAX else ['--deny-allocation',str(case[-1])]
                actual=json.loads(run([bins/'nativeC','reference',src,'range_case',*map(str,case[:-1]),*flags]))
                assert actual==dict(status='ok' if ok=='1' else 'err',result=int(code) if ok=='1' else None),(case,actual)
                print(*case,json.dumps(actual),file=ref)
                refs+=1
    report=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
                checked=checked,rust=rust,histories=len(cases),accepted=accepted,interrupted=interrupted,
                invalid=invalid,setup_refusals=setups,original_releases=released,reference=refs)
    (out/'qualification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(report)


if __name__=='__main__':
    qualify(*map(Path,sys.argv[1:]))
