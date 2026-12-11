"""Compare width-typed row capacity, exact backing ownership and flattening with Rust 1.88."""
from itertools import product
from pathlib import Path
import json
import os
import struct
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from core.bench.host_oracle import check_history
from core.tests.integration.reference_cases import Call

MAX=2**64-1

def run(argv,tape=None):
    p=subprocess.run(argv,input=tape,text=True,capture_output=True)
    if p.returncode: raise RuntimeError((list(map(str,argv)),p.stdout[-300:],p.stderr[-1400:]))
    return p.stdout

def qualify(issuer,out):
    out.mkdir()
    bins=issuer/'.lake/build/bin'
    source=HERE/'owners.vive'
    checked=run([bins/'vive','check',source]).strip()
    rust=run([os.environ['RUSTC'],'--version']).strip()
    assert rust.startswith('rustc 1.88.0 ')
    run([os.environ['RUSTC'],'--edition=2021','-O',HERE/'stock.rs','-o',out/'stock'])
    native=[]
    for label,observe,flags in [('release',False,['-O3']),('observed',True,['-O3']),('fatal',True,['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        work=out/label
        work.mkdir()
        extra=[]
        src=source
        if observe:
            src=work/'owners.vive'
            relative=os.path.relpath(HERE/'../../std/fixed_rows.vive',work)
            text=source.read_text().replace('../../std/fixed_rows.vive',relative).replace(
                'private proc checkpoint in val phase:word ok = err =\n  return ok\nend',
                'private foreign trusted nounwind proc checkpoint c flatten_checkpoint in phase:word ok = err =')
            src.write_text(text)
            extra=['--trust-foreign-module',src]
        (work/'unit.c').write_text(run([bins/'nativeC','export',src,'flatten_case','vive_flatten',*extra]))
        exe=work/'runner'
        run([os.environ['CC'],*flags,*(['-DOBSERVE_FLAT'] if observe else []),'-std=c11','-I',work,'-I',issuer/'runtime',HERE/'native.c','-o',exe])
        native.append(exe)
    normal=sorted(set((*row,MAX) for row in product(range(4),(0,1,2,5,9),(0,1,4,8),(0,1,3,MAX)))|
                  {(width,2,MAX,0,MAX) for width in (0,2,3)})
    wire=lambda rows: ''.join(' '.join(map(str,row))+'\n' for row in rows)
    nominal=run([out/'stock'],wire(normal)).splitlines()
    denied=[]
    for case,data in zip(normal,nominal,strict=True):
        width,n,cap,bad,_=case
        if n in (0,2,5) and cap in (0,1,4) and bad in (0,3):
            denied.extend([(*case[:-1],i) for i in range(int(data.split()[2]))])
    cases=normal+denied
    outputs=[run([exe],wire(cases)).splitlines() for exe in [out/'stock',*native]]
    observations=releases=setup=guard=offers=0
    refs = []
    with (out/'histories.tsv').open('w') as tape:
        for i,(case,a,b,c,d) in enumerate(zip(cases,*outputs,strict=True)):
            assert a==b==c==d,(case,a,b,c,d)
            fields=a.split()
            ok,code,attempts=map(int,fields[:3])
            events=fields[9:]
            assert len(events)==len({e.split(':')[0] for e in events})
            observations+=ok
            setup+=not ok
            guard+=ok and code==2
            offers+=ok and code==4
            releases+=len(events)
            print(*case,a,file=tape)
            if i%41==0 or (i>=len(normal) and i%13==0):
                image = struct.pack("<6Q", *map(int, fields[3:9]))
                dst = "hex:" + "00" * len(image)
                call = Call("flatten_case", (dst, *case[:-1]), code if ok else None, after=image,
                            fuel=2_000_000, deny=-1 if case[-1] == MAX else case[-1])
                refs.append(((*case, *fields[:9]), call))
    count = check_history(issuer, source, out, refs)
    reference = f"{count} complete typed-row frames"
    controls={}
    for name in ('crossed','forged'):
        f=HERE/(name+'.vive')
        for tool,argv in [('check',[bins/'vive','check',f]),('export',[bins/'nativeC','export',f,'crossed' if name=='crossed' else 'forge','bad'])]:
            p=subprocess.run(argv,text=True,capture_output=True)
            assert p.returncode==1 and (('WidthOdd' in p.stderr and 'WidthEven' in p.stderr) if name=='crossed' else 'private' in p.stderr),(name,tool,p.stderr)
            controls[name+'/'+tool]=p.stderr.strip()
    result=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),checked=checked,rust=rust,
                ordinary=len(normal),injected_denials=len(denied),unchanged_backing_snapshots=observations,
                setup_refusals=setup,wrong_width_rows=guard,returned_growth_offers=offers,original_releases=releases,reference=reference,controls=controls)
    (out/'qualification.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result)

if __name__=='__main__':
    qualify(*map(Path,sys.argv[1:]))
