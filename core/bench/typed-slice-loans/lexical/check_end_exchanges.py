"""Exchange original owners through lexical equivalents of split_first_mut and split_last_mut."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[2]


def run(argv,stdin=None):
    return subprocess.run(argv,input=stdin,text=True,capture_output=True,check=True).stdout


def tape(rows):
    return ''.join(' '.join(map(str,row))+'\n' for row in rows)


def qualify(out):
    out.mkdir();bins=CORE/'.lake/build/bin'
    src=out/'ends.vive'
    base=(HERE.parent/'witness.vive').read_text()
    owned = os.path.relpath(HERE.parent / "owned_halves.vive", out)
    selected = os.path.relpath(HERE / "end_exchanges.vive", out)
    base = base.replace('"owned_halves.vive"', f'"{owned}"')
    src.write_text(f'import "{selected}" (edit_child_end)\n' +
                   base.replace('call edit_owned_halves<Duty>', 'call edit_child_end<Duty>'))
    (out/'unit.c').write_text(run([bins/'nativeC','export',src,'witness','vive_shift']))
    rust=os.environ['RUSTC'];version=run([rust,'--version']).strip();assert version.startswith('rustc 1.88.0 ')
    stock=out/'stock';run([rust,'--edition=2021','-O',HERE/'end_exchange_stock.rs','-o',stock])
    maximum=(1<<64)-1
    cases=[(cut,side,at,8*last+i) for cut,side,at,last,i in product((0,1,2,3,4,5,maximum),(0,1),(0,1,2,3,4,maximum),(0,1),range(7))]
    physical=tape([(*c,-1) for c in cases]);(out/'cases.tsv').write_text(tape(cases))
    gold=run([stock],tape(cases)).splitlines();(out/'stock.tsv').write_text('\n'.join(gold)+'\n')
    actual=[]
    for label,flags in [('release',['-O3','-march=x86-64-v3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        exe=out/label;run([os.environ['CC'],'-std=c11',*flags,'-I',CORE/'runtime','-I',out,CORE/'bench/vector-shifts/audit.c','-o',exe])
        actual.append(run([exe],physical).splitlines())
    assert actual[0]==actual[1];(out/'native.tsv').write_text('\n'.join(actual[0])+'\n')
    identity={tag:i+1 for i,tag in enumerate((11,22,33,44,101,202))}
    outcome={};refs=[]
    for k,(c,left,right) in enumerate(zip(cases,actual[0],gold,strict=True)):
        ok,value,attempts,*events=left.split();expected,*tags=map(int,right.split())
        assert (int(ok),int(value),int(attempts))==(1,expected,7),c
        assert [tuple(map(int,x.split(','))) for x in events]==[(identity[t],16,t) for t in tags],c
        if c[3]&7==6: outcome[expected]=outcome.get(expected,0)+1
        if k%31==0:refs.append((*c,expected))
    inputs=out/'reference-input.tsv';inputs.write_text(tape(refs))
    reference=run(['lean','--run',HERE/'NestedReference.lean',src,inputs,'witness']).strip()
    facts=dict(source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),rust=version,observations=len(cases),
               original_owner_releases=len(cases)*6,operation_status=outcome,reference=reference)
    (out/'qualification.json').write_text(json.dumps(facts,indent=2)+'\n');print(facts,flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('out',type=Path);qualify(p.parse_args().out)
